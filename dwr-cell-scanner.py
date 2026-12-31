#!/usr/bin/env python3
"""
DWR Cellular Signal Scanner (Tkinter)
LTE signal monitor, recorder, and visualizer.

License: GNU General Public License v3.0 (GPL-3.0)
Source:  https://github.com/hahahararara/dwr-cell-scanner
"""

from __future__ import annotations

import argparse
import csv
import glob
import json
import math
import os
import queue
import re
import subprocess
import threading
import time
import urllib.error
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
from collections import deque
from dataclasses import asdict, dataclass
from datetime import datetime
from pathlib import Path
from typing import Callable

import tkinter as tk
from tkinter import filedialog, messagebox, ttk

APP_TITLE = "DWR Cellular Signal Scanner"
REPO_URL = "https://github.com/hahahararara/dwr-cell-scanner"
LICENSE_LINE = "Licensed under the GNU General Public License v3.0 (GPL-3.0)."

MODE_HYBRID = "Hybrid"
MODE_WEB = "Web UI"
MODE_AT = "AT Commands"
MODES = (MODE_HYBRID, MODE_WEB, MODE_AT)

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL_NAMES = ("sprd-at-tty", ".sprd-at-tty")
SEARCH_DIRS = ("/usr/bin", HERE)
DEFAULT_DEVICE = "/dev/ttyUSB0"
DEFAULT_HOST = "http://192.168.0.1"
AT_TIMEOUT_MS = 3000
PROCESS_TIMEOUT_S = 30
HTTP_TIMEOUT_S = 5

# Spreadtrum AT+SPLBAND field order: TDD 49-64, TDD 33-48, FDD 17-32, FDD 1-16, FDD 65-80
FIELD_BASES = [49, 33, 17, 1, 65]

REGISTRATION_STATUS = {
    0: "Not registered",
    1: "Registered (home)",
    2: "Searching",
    3: "Denied",
    4: "Unknown",
    5: "Registered (roaming)",
}

HELP_TEXT = """\
MODES
- Hybrid: Uses AT + Web UI together. Cross-checks dBm, combines RSRP/RSRQ/
  registration (AT) with active band/SINR (Web UI), and falls back if one fails.
- Web UI: HTTP dashboard only (active band, SINR, firmware, fallback dBm).
- AT Commands: Serial AT helper only (CSQ/BER, CEREG, CESQ RSRP/RSRQ, bands).

METRICS
- RSSI (dBm): Wideband signal power.
- RSRP (dBm): Reference Signal Received Power.
- RSRQ (dB): Reference Signal Received Quality (enabled by default).
- SINR (dB): Signal-to-Interference-plus-Noise Ratio.
"""


class ModemError(Exception):
    pass


def is_executable(path: str | None) -> bool:
    return bool(path) and os.path.isfile(path) and os.access(path, os.X_OK)


def find_tool() -> str | None:
    for directory in SEARCH_DIRS:
        for name in TOOL_NAMES:
            candidate = os.path.join(directory, name)
            if is_executable(candidate):
                return os.path.abspath(candidate)
    return None


def detect_serial_devices() -> list[str]:
    found: list[str] = []
    for pattern in ("/dev/ttyUSB*", "/dev/ttyACM*"):
        found.extend(sorted(glob.glob(pattern)))
    if DEFAULT_DEVICE not in found:
        found.insert(0, DEFAULT_DEVICE)
    return found


def signal_rating(dbm: float | None) -> str:
    if dbm is None:
        return "No signal"
    if dbm >= -80:
        return "Excellent"
    if dbm >= -90:
        return "Good"
    if dbm >= -100:
        return "Fair"
    return "Poor"


def mask_imei(imei: str) -> str:
    cleaned = (imei or "").strip()
    if not cleaned or cleaned == "—":
        return "—"
    if len(cleaned) <= 6:
        return "*" * len(cleaned)
    return f"{cleaned[:3]}{'*' * (len(cleaned) - 5)}{cleaned[-2:]}"


def decode_splband_output(raw: str) -> list[int]:
    match = re.search(r"\+SPLBAND:\s*([-\d,\s]+)", raw)
    if not match:
        return []
    vals: list[int] = []
    for token in match.group(1).split(","):
        token = token.strip()
        if not token:
            continue
        try:
            vals.append(int(token, 0) if token.lower().startswith("0x") else int(token))
        except ValueError:
            continue
    if len(vals) == len(FIELD_BASES) + 1:
        vals = vals[1:]
    if len(vals) != len(FIELD_BASES):
        return []
    return sorted(
        base + bit
        for val, base in zip(vals, FIELD_BASES)
        for bit in range(16)
        if val & (1 << bit)
    )


def format_band_token(token: str) -> str:
    cleaned = (token or "").strip()
    if not cleaned:
        return ""
    digits = re.sub(r"[^0-9]", "", cleaned)
    return f"B{digits}" if digits else cleaned


def format_bands(bands: list[int] | None) -> str:
    if not bands:
        return "—"
    return ", ".join(f"B{b}" for b in bands)


def clean_at_lines(raw: str) -> str:
    lines = [
        line.strip()
        for line in (raw or "").splitlines()
        if line.strip() and line.strip().upper() not in ("OK", "AT")
    ]
    return " | ".join(lines)


def parse_rsrp_rsrq(raw: str) -> tuple[float | None, float | None]:
    if not raw or "ERROR" in raw.upper():
        return None, None
    rsrp_m = re.search(r"RSRP[^-\d]*(-?\d+(?:\.\d+)?)", raw, re.IGNORECASE)
    rsrq_m = re.search(r"RSRQ[^-\d]*(-?\d+(?:\.\d+)?)", raw, re.IGNORECASE)
    rsrp = float(rsrp_m.group(1)) if rsrp_m else None
    rsrq = float(rsrq_m.group(1)) if rsrq_m else None
    if rsrp is not None or rsrq is not None:
        return rsrp, rsrq

    cesq = re.search(r"\+CESQ:\s*(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)", raw)
    if cesq:
        rsrq_raw, rsrp_raw = int(cesq.group(5)), int(cesq.group(6))
        rsrq_val = (rsrq_raw * 0.5) - 19.5 if rsrq_raw != 255 else None
        rsrp_val = float(rsrp_raw - 140) if rsrp_raw != 255 else None
        return rsrp_val, rsrq_val
    return None, None


@dataclass
class DashboardInfo:
    active_band: str = ""
    sinr: str = ""
    dbm: int | None = None
    network_type: str = ""
    sw_version: str = ""
    raw_xml: str = ""


def fetch_dashboard(host: str) -> DashboardInfo:
    base = (host or DEFAULT_HOST).strip().rstrip("/")
    if not base.startswith(("http://", "https://")):
        base = "http://" + base
    url = f"{base}/jsonp_dashboard?callback=info"

    req = urllib.request.Request(
        url,
        headers={
            "Accept": "*/*",
            "Cache-Control": "no-cache",
            "User-Agent": "dwr-cell-scanner",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT_S) as resp:
            body = resp.read().decode("utf-8", errors="replace").strip()
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise ModemError(f"Web UI unreachable: {exc}") from exc

    match = re.search(r"^\s*info\s*\(\s*(\".*\")\s*\)\s*;?\s*$", body, re.DOTALL)
    if match:
        xml_text = json.loads(match.group(1))
    else:
        start = body.find("<deviceinfo")
        end = body.rfind("</deviceinfo>")
        if start == -1 or end == -1:
            raise ModemError("Unexpected Web UI response format.")
        xml_text = body[start : end + len("</deviceinfo>")]

    try:
        root = ET.fromstring(xml_text)
    except ET.ParseError as exc:
        raise ModemError(f"Web UI XML parse error: {exc}") from exc

    fields = {el.tag.strip(): (el.text or "").strip() for el in root.iter()}
    dbm_val: int | None = None
    dbm_match = re.search(r"(-?\d+)\s*dBm", fields.get("strengthDbm", ""), re.IGNORECASE)
    if dbm_match:
        dbm_val = int(dbm_match.group(1))

    return DashboardInfo(
        active_band=format_band_token(fields.get("dashBand", "")),
        sinr=fields.get("dashSinr", ""),
        dbm=dbm_val,
        network_type=fields.get("networkType", ""),
        sw_version=fields.get("swVersion", ""),
        raw_xml=xml_text,
    )


@dataclass
class SignalSample:
    timestamp: str
    epoch: float
    source_mode: str
    dbm: int | None
    rsrp: float | None
    rsrq: float | None
    sinr: str
    csq_raw: int | None
    ber: int | None
    reg_code: int | None
    reg_text: str
    active_band: str
    allowed_bands: str
    accuracy_note: str = ""
    band_changed: bool = False

    @property
    def rating(self) -> str:
        return signal_rating(self.rsrp if self.rsrp is not None else self.dbm)

    @property
    def score(self) -> float:
        if self.rsrp is not None:
            return self.rsrp
        if self.dbm is not None:
            return float(self.dbm)
        return -999.0


@dataclass
class ModemInfo:
    manufacturer: str = "—"
    model: str = "—"
    imei: str = "—"
    operator: str = "—"
    active_band: str = "—"
    sinr: str = "—"
    sw_version: str = "—"
    allowed_bands: list[int] | None = None
    at_available: bool = False
    web_available: bool = False
    raw_dump: str = ""


class ModemClient:
    def __init__(self, tool: str | None, device: str, host: str, use_at: bool, use_web: bool):
        self.tool = tool
        self.device = device
        self.host = host
        self.use_at = use_at
        self.use_web = use_web

    def at_ready(self) -> bool:
        return self.use_at and is_executable(self.tool) and bool(self.device.strip())

    def send(self, cmd: str, timeout_ms: int = AT_TIMEOUT_MS) -> str:
        if not self.at_ready() or not self.tool:
            raise ModemError("AT helper unavailable.")
        try:
            proc = subprocess.run(
                [self.tool, "-d", self.device, "-t", str(timeout_ms), cmd],
                capture_output=True,
                text=True,
                timeout=PROCESS_TIMEOUT_S,
            )
        except subprocess.TimeoutExpired as exc:
            raise ModemError(f"AT timeout ({cmd})") from exc
        except OSError as exc:
            raise ModemError(f"AT execution failed: {exc}") from exc
        return proc.stdout + proc.stderr

    def _try_send(self, cmd: str) -> str:
        try:
            return self.send(cmd)
        except ModemError:
            return ""

    def read_allowed_bands(self) -> list[int]:
        out = self.send("AT+SPLBAND=0")
        bands = decode_splband_output(out)
        if not bands and "ERROR" in out.upper():
            raise ModemError("AT+SPLBAND=0 rejected.")
        return bands

    def read_info(self) -> ModemInfo:
        info = ModemInfo()
        sections: list[str] = []

        if self.at_ready():
            at_ok = False
            for cmd, attr in (
                ("AT+CGMI", "manufacturer"),
                ("AT+CGMM", "model"),
                ("AT+CGSN", "imei"),
                ("AT+COPS?", "operator"),
            ):
                out = self._try_send(cmd)
                cleaned = clean_at_lines(out)
                if cleaned and "ERROR" not in cleaned.upper():
                    at_ok = True
                    if attr == "operator":
                        match = re.search(r'\+COPS:\s*\d+,\d+,"([^"]+)"', out)
                        if match:
                            cleaned = match.group(1)
                    setattr(info, attr, cleaned[:120])
                    log_val = mask_imei(cleaned) if attr == "imei" else cleaned
                    sections.append(f"AT {cmd} -> {log_val}")
            info.at_available = at_ok
            try:
                allowed = self.read_allowed_bands()
                info.allowed_bands = allowed
                info.at_available = True
                sections.append(f"AT AT+SPLBAND=0 -> {format_bands(allowed)}")
            except ModemError as exc:
                info.allowed_bands = []
                sections.append(f"AT AT+SPLBAND=0 -> {exc}")
        elif self.use_at:
            sections.append("AT -> binary not found")

        if self.use_web:
            try:
                dash = fetch_dashboard(self.host)
                info.web_available = True
                info.active_band = dash.active_band or "—"
                info.sinr = f"{dash.sinr} dB" if dash.sinr else "—"
                info.sw_version = dash.sw_version or "—"
                if dash.network_type and info.operator == "—":
                    info.operator = dash.network_type
                sections.append(f"Web UI -> active={info.active_band} sinr={info.sinr} sw={info.sw_version}")
            except ModemError as exc:
                sections.append(f"Web UI -> {exc}")

        if not info.at_available and not info.web_available:
            raise ModemError("No enabled source responded.")

        info.raw_dump = "\n".join(sections)
        return info

    def poll_signal(self, allowed_cache: str = "") -> SignalSample:
        now = time.time()
        stamp = datetime.fromtimestamp(now).strftime("%H:%M:%S")

        at_ok = False
        web_ok = False
        csq_raw: int | None = None
        ber: int | None = None
        at_dbm: int | None = None
        rsrp: float | None = None
        rsrq: float | None = None
        reg_code: int | None = None
        reg_text = "Unavailable"
        allowed = allowed_cache

        if self.at_ready():
            try:
                csq_out = self.send("AT+CSQ")
                reg_out = self.send("AT+CEREG?")
                cesq_out = self._try_send("AT+CESQ")
                at_ok = True

                csq_m = re.search(r"\+CSQ:\s*(\d+)\s*,\s*(\d+)", csq_out) or re.search(r"\+CSQ:\s*(\d+)", csq_out)
                if csq_m:
                    csq_raw = int(csq_m.group(1))
                    if csq_m.lastindex and csq_m.lastindex >= 2:
                        ber = int(csq_m.group(2))
                    if csq_raw != 99:
                        at_dbm = csq_raw - 140

                reg_m = re.search(r"\+CEREG:\s*(?:\d+,\s*)?(\d+)", reg_out)
                if reg_m:
                    reg_code = int(reg_m.group(1))
                    reg_text = REGISTRATION_STATUS.get(reg_code, f"Code {reg_code}")

                rsrp, rsrq = parse_rsrp_rsrq(cesq_out)
                if not allowed:
                    decoded = self.read_allowed_bands()
                    if decoded:
                        allowed = format_bands(decoded)
            except ModemError:
                at_ok = False

        web_band = ""
        web_sinr = ""
        web_dbm: int | None = None
        if self.use_web:
            try:
                dash = fetch_dashboard(self.host)
                web_ok = True
                web_band = dash.active_band
                web_sinr = dash.sinr
                web_dbm = dash.dbm
            except ModemError:
                web_ok = False

        if not at_ok and not web_ok:
            raise ModemError("All enabled sources failed.")

        if at_ok and web_ok:
            source_mode = "Hybrid"
        elif at_ok:
            source_mode = "AT"
        else:
            source_mode = "Web"

        dbm = at_dbm if at_dbm is not None else web_dbm
        active_band = web_band or "—"

        notes: list[str] = []
        if at_ok and web_ok:
            notes.append("Cross-checked")
            if at_dbm is not None and web_dbm is not None and abs(at_dbm - web_dbm) >= 4:
                notes.append(f"dBm delta {at_dbm - web_dbm:+d}")
        elif at_ok and self.use_web:
            notes.append("Web offline; AT fallback")
        elif web_ok and self.use_at:
            notes.append("AT offline; Web fallback")
        elif at_ok:
            notes.append("AT only (no SINR/band)")
        else:
            notes.append("Web only (no RSRP/RSRQ/reg)")

        return SignalSample(
            timestamp=stamp,
            epoch=now,
            source_mode=source_mode,
            dbm=dbm,
            rsrp=rsrp,
            rsrq=rsrq,
            sinr=web_sinr,
            csq_raw=csq_raw,
            ber=ber,
            reg_code=reg_code,
            reg_text=reg_text,
            active_band=active_band,
            allowed_bands=allowed or "—",
            accuracy_note="; ".join(notes),
        )


class SignalChart(tk.Canvas):
    def __init__(self, parent: tk.Widget, height: int = 230) -> None:
        super().__init__(parent, height=height, bg="#111827", highlightthickness=1, highlightbackground="#374151")
        self.samples: list[SignalSample] = []
        self.show_dbm = True
        self.show_rsrp = True
        self.show_rsrq = True
        self.show_thresholds = True
        self.autoscale = False
        self.hover_idx: int | None = None
        self.bind("<Configure>", lambda _e: self.redraw())
        self.bind("<Motion>", self._on_motion)
        self.bind("<Leave>", lambda _e: self._clear_hover())

    def set_data(self, samples: list[SignalSample], *, show_dbm: bool, show_rsrp: bool, show_rsrq: bool, show_thresholds: bool, autoscale: bool) -> None:
        self.samples = list(samples)
        self.show_dbm = show_dbm
        self.show_rsrp = show_rsrp
        self.show_rsrq = show_rsrq
        self.show_thresholds = show_thresholds
        self.autoscale = autoscale
        self.redraw()

    def _clear_hover(self) -> None:
        self.hover_idx = None
        self.redraw()

    def _on_motion(self, event: tk.Event) -> None:
        if not self.samples:
            return
        w = max(self.winfo_width(), 200)
        pad_l, pad_r = 56, 18
        plot_w = max(w - pad_l - pad_r, 1)
        rel = (event.x - pad_l) / plot_w
        idx = max(0, min(len(self.samples) - 1, round(rel * (len(self.samples) - 1))))
        if idx != self.hover_idx:
            self.hover_idx = idx
            self.redraw()

    def _bounds(self) -> tuple[float, float]:
        if not self.autoscale:
            return -125.0, -55.0
        vals: list[float] = []
        for s in self.samples:
            if self.show_dbm and s.dbm is not None:
                vals.append(float(s.dbm))
            if self.show_rsrp and s.rsrp is not None:
                vals.append(s.rsrp)
        if not vals:
            return -125.0, -55.0
        lo = math.floor((min(vals) - 4) / 5) * 5
        hi = math.ceil((max(vals) + 4) / 5) * 5
        return float(lo), max(float(hi), lo + 15.0)

    def _y_map(self, val: float, vmin: float, vmax: float, top: int, bottom: int) -> float:
        clamped = max(vmin, min(vmax, val))
        ratio = (clamped - vmin) / max(vmax - vmin, 1e-9)
        return bottom - ratio * (bottom - top)

    def _plot_series(self, vals: list[float | None], color: str, vmin: float, vmax: float, pad_l: int, plot_w: int, top: int, bottom: int) -> None:
        n = len(vals)
        pts: list[float] = []
        for i, v in enumerate(vals):
            if v is None:
                continue
            x = pad_l + (i / max(n - 1, 1)) * plot_w
            y = self._y_map(v, vmin, vmax, top, bottom)
            pts.extend((x, y))
            self.create_oval(x - 2.3, y - 2.3, x + 2.3, y + 2.3, fill=color, outline="")
        if len(pts) >= 4:
            self.create_line(pts, fill=color, width=2)

    def redraw(self) -> None:
        self.delete("all")
        w = max(self.winfo_width(), 240)
        h = max(self.winfo_height(), 140)
        pad_l, pad_r, pad_t, pad_b = 56, 18, 18, 28
        plot_w = max(w - pad_l - pad_r, 10)
        plot_h = max(h - pad_t - pad_b, 10)
        bottom = pad_t + plot_h

        vmin, vmax = self._bounds()
        self.create_rectangle(pad_l, pad_t, pad_l + plot_w, bottom, outline="#4b5563")

        if self.show_thresholds:
            for t_val, color in ((-80.0, "#10b981"), (-95.0, "#f59e0b"), (-110.0, "#ef4444")):
                if vmin <= t_val <= vmax:
                    y = self._y_map(t_val, vmin, vmax, pad_t, bottom)
                    self.create_line(pad_l, y, pad_l + plot_w, y, fill=color, dash=(3, 4), width=1)
                    self.create_text(pad_l - 8, y, text=f"{int(t_val)}", fill="#9ca3af", anchor="e", font=("TkFixedFont", 8))

        self.create_text(pad_l - 8, pad_t, text=f"{int(vmax)}", fill="#9ca3af", anchor="e", font=("TkFixedFont", 8))
        self.create_text(pad_l - 8, bottom, text=f"{int(vmin)}", fill="#9ca3af", anchor="e", font=("TkFixedFont", 8))

        if not self.samples:
            self.create_text(pad_l + plot_w / 2, pad_t + plot_h / 2, text="Press Start Scan or Scan Once to begin monitoring", fill="#9ca3af", font=("TkDefaultFont", 10))
            return

        n = len(self.samples)
        for i, s in enumerate(self.samples):
            if s.band_changed:
                x = pad_l + (i / max(n - 1, 1)) * plot_w
                self.create_line(x, pad_t, x, bottom, fill="#f97316", dash=(4, 3), width=1.5)
                self.create_text(x + 3, pad_t + 9, text=s.active_band, fill="#fdba74", anchor="w", font=("TkFixedFont", 8))

        if self.show_dbm:
            self._plot_series([float(s.dbm) if s.dbm is not None else None for s in self.samples], "#38bdf8", vmin, vmax, pad_l, plot_w, pad_t, bottom)
        if self.show_rsrp:
            self._plot_series([s.rsrp for s in self.samples], "#34d399", vmin, vmax, pad_l, plot_w, pad_t, bottom)
        if self.show_rsrq:
            self._plot_series([s.rsrq for s in self.samples], "#fbbf24", -25.0, -3.0, pad_l, plot_w, pad_t, bottom)

        self.create_text(pad_l, h - 10, text=self.samples[0].timestamp, fill="#9ca3af", anchor="w", font=("TkFixedFont", 8))
        self.create_text(pad_l + plot_w, h - 10, text=f"{self.samples[-1].timestamp} (n={n})", fill="#9ca3af", anchor="e", font=("TkFixedFont", 8))

        if self.hover_idx is not None and 0 <= self.hover_idx < n:
            s = self.samples[self.hover_idx]
            x = pad_l + (self.hover_idx / max(n - 1, 1)) * plot_w
            self.create_line(x, pad_t, x, bottom, fill="#e5e7eb", dash=(2, 2))
            tip = f"{s.timestamp} [{s.source_mode}] {s.active_band} RSSI:{s.dbm if s.dbm is not None else '—'} RSRP:{s.rsrp if s.rsrp is not None else '—'} RSRQ:{s.rsrq if s.rsrq is not None else '—'}"
            tx = min(max(x, pad_l + 160), pad_l + plot_w - 160)
            self.create_rectangle(tx - 235, pad_t + 4, tx + 235, pad_t + 24, fill="#1f2937", outline="#9ca3af")
            self.create_text(tx, pad_t + 14, text=tip[:96], fill="#f9fafb", font=("TkFixedFont", 8))


class ScannerApp:
    def __init__(self, root: tk.Tk, tool: str | None, device: str, host: str) -> None:
        self.root = root
        self.tool_path = os.path.abspath(tool) if tool else None
        self.mode_var = tk.StringVar(value=MODE_HYBRID)
        self.device_var = tk.StringVar(value=device)
        self.host_var = tk.StringVar(value=host)
        self.interval_var = tk.StringVar(value="2s")
        self.record_var = tk.BooleanVar(value=False)
        self.redact_imei_var = tk.BooleanVar(value=True)
        self.csv_path_var = tk.StringVar(value=str(Path.cwd() / "signal_samples.csv"))
        self.filter_var = tk.StringVar(value="")

        self.plot_dbm_var = tk.BooleanVar(value=True)
        self.plot_rsrp_var = tk.BooleanVar(value=True)
        self.plot_rsrq_var = tk.BooleanVar(value=True)
        self.plot_thresholds_var = tk.BooleanVar(value=True)
        self.plot_autoscale_var = tk.BooleanVar(value=False)
        self.pause_chart_var = tk.BooleanVar(value=False)

        self.kpi_active_band = tk.StringVar(value="—")
        self.kpi_rssi = tk.StringVar(value="—")
        self.kpi_rsrp = tk.StringVar(value="—")
        self.kpi_rsrq = tk.StringVar(value="—")
        self.kpi_sinr = tk.StringVar(value="—")
        self.kpi_quality = tk.StringVar(value="—")
        self.kpi_loss = tk.StringVar(value="0%")
        self.allowed_bands_var = tk.StringVar(value="Allowed: —")
        self.mode_info_var = tk.StringVar(value="")
        self.best_var = tk.StringVar(value="Best: —")
        self.status_var = tk.StringVar(value="Idle")
        self.summary_var = tk.StringVar(value="Samples: 0  Jitter: —  Reg Δ: 0  Band Δ: 0")

        self.scanning = False
        self.poll_inflight = False
        self.info_inflight = False
        self.total_polls = 0
        self.failed_polls = 0
        self.reg_changes = 0
        self.band_changes = 0
        self.last_reg_code: int | None = None
        self.last_active_band: str | None = None
        self.allowed_cache = ""
        self.last_info: ModemInfo | None = None
        self.best_sample: SignalSample | None = None
        self.samples: deque[SignalSample] = deque(maxlen=1500)
        self.sample_iids: dict[int, str] = {}
        self.results: queue.Queue[tuple[Callable, tuple]] = queue.Queue()
        self._csv_file = None
        self._csv_writer = None

        self._build_ui()
        self._refresh_controls()
        self.root.after(100, self._drain_results)
        self.root.after(1000, self._scan_tick)
        self.root.after(200, self._startup_read)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _uses_at(self) -> bool:
        return self.mode_var.get() in (MODE_HYBRID, MODE_AT)

    def _uses_web(self) -> bool:
        return self.mode_var.get() in (MODE_HYBRID, MODE_WEB)

    def _at_ready(self) -> bool:
        return is_executable(self.tool_path) and bool(self.device_var.get().strip())

    def _can_poll(self) -> bool:
        if self.mode_var.get() == MODE_HYBRID:
            return self._at_ready() or bool(self.host_var.get().strip())
        if self.mode_var.get() == MODE_AT:
            return self._at_ready()
        return bool(self.host_var.get().strip())

    def _client(self) -> ModemClient | None:
        if not self._can_poll():
            return None
        return ModemClient(
            tool=self.tool_path,
            device=self.device_var.get().strip(),
            host=self.host_var.get().strip() or DEFAULT_HOST,
            use_at=self._uses_at(),
            use_web=self._uses_web(),
        )

    def _build_ui(self) -> None:
        self.root.title(APP_TITLE)
        self.root.minsize(960, 720)
        self.root.geometry("1120x780")

        outer = ttk.Frame(self.root, padding=10)
        outer.pack(fill="both", expand=True)

        top = ttk.LabelFrame(outer, text="Connection & Mode", padding=8)
        top.pack(fill="x", pady=(0, 8))
        top.columnconfigure(3, weight=1)
        top.columnconfigure(5, weight=1)

        ttk.Label(top, text="Mode:").grid(row=0, column=0, sticky="w")
        self.mode_combo = ttk.Combobox(top, textvariable=self.mode_var, values=list(MODES), state="readonly", width=13)
        self.mode_combo.grid(row=0, column=1, sticky="w", padx=(4, 10))
        self.mode_combo.bind("<<ComboboxSelected>>", lambda _e: self._on_mode_change())

        ttk.Label(top, text="Port:").grid(row=0, column=2, sticky="w")
        self.device_combo = ttk.Combobox(top, textvariable=self.device_var, values=detect_serial_devices())
        self.device_combo.grid(row=0, column=3, sticky="ew", padx=(4, 8))

        ttk.Label(top, text="Web UI:").grid(row=0, column=4, sticky="w")
        self.host_entry = ttk.Entry(top, textvariable=self.host_var)
        self.host_entry.grid(row=0, column=5, sticky="ew", padx=(4, 8))

        self.rescan_btn = ttk.Button(top, text="Rescan", command=self.rescan_devices)
        self.rescan_btn.grid(row=0, column=6, padx=(0, 6))
        self.browse_tool_btn = ttk.Button(top, text="AT Binary…", command=self.browse_tool)
        self.browse_tool_btn.grid(row=0, column=7)

        info_row = ttk.Frame(top)
        info_row.grid(row=1, column=0, columnspan=8, sticky="ew", pady=(6, 0))
        ttk.Label(info_row, textvariable=self.mode_info_var).pack(side="left")

        r1 = ttk.Frame(top)
        r1.grid(row=2, column=0, columnspan=8, sticky="ew", pady=(8, 0))
        self.toggle_btn = ttk.Button(r1, text="Start Scan", command=self.toggle_scan)
        self.toggle_btn.pack(side="left")
        self.once_btn = ttk.Button(r1, text="Scan Once", command=self.scan_once)
        self.once_btn.pack(side="left", padx=(6, 0))
        self.jump_best_btn = ttk.Button(r1, text="Jump to Best", command=self.jump_to_best)
        self.jump_best_btn.pack(side="left", padx=(6, 0))

        ttk.Label(r1, text="Interval:").pack(side="left", padx=(14, 4))
        self.interval_combo = ttk.Combobox(r1, textvariable=self.interval_var, values=["1s", "2s", "5s", "10s", "30s"], state="readonly", width=6)
        self.interval_combo.pack(side="left")

        self.export_btn = ttk.Button(r1, text="Export JSON", command=self.export_json)
        self.export_btn.pack(side="right")
        self.clear_btn = ttk.Button(r1, text="Clear", command=self.clear_history)
        self.clear_btn.pack(side="right", padx=(0, 6))
        ttk.Button(r1, text="About", command=self.show_about).pack(side="right", padx=(0, 6))
        ttk.Button(r1, text="Help", command=self.show_help).pack(side="right", padx=(0, 6))

        r2 = ttk.Frame(top)
        r2.grid(row=3, column=0, columnspan=8, sticky="ew", pady=(8, 0))
        r2.columnconfigure(1, weight=1)
        self.record_chk = ttk.Checkbutton(r2, text="Record CSV", variable=self.record_var, command=self._toggle_recording)
        self.record_chk.grid(row=0, column=0, sticky="w")
        self.csv_entry = ttk.Entry(r2, textvariable=self.csv_path_var)
        self.csv_entry.grid(row=0, column=1, sticky="ew", padx=(6, 6))
        self.csv_browse_btn = ttk.Button(r2, text="Browse…", command=self.choose_csv)
        self.csv_browse_btn.grid(row=0, column=2, padx=(0, 10))
        ttk.Checkbutton(r2, text="Redact IMEI", variable=self.redact_imei_var).grid(row=0, column=3, sticky="w", padx=(0, 10))
        ttk.Label(r2, textvariable=self.allowed_bands_var, font=("TkFixedFont", 9, "bold")).grid(row=0, column=4, columnspan=4, sticky="e")

        kpi_bar = ttk.Frame(outer)
        kpi_bar.pack(fill="x", pady=(0, 8))
        for title, var in (
            ("Active Band", self.kpi_active_band),
            ("RSSI", self.kpi_rssi),
            ("RSRP", self.kpi_rsrp),
            ("RSRQ", self.kpi_rsrq),
            ("SINR", self.kpi_sinr),
            ("Quality", self.kpi_quality),
            ("Drop Rate", self.kpi_loss),
        ):
            card = ttk.LabelFrame(kpi_bar, text=title, padding=(8, 4))
            card.pack(side="left", fill="x", expand=True, padx=(0, 6))
            ttk.Label(card, textvariable=var, font=("TkFixedFont", 11, "bold")).pack(anchor="w")

        tabs = ttk.Notebook(outer)
        tabs.pack(fill="both", expand=True)

        viz = ttk.Frame(tabs, padding=8)
        tabs.add(viz, text="Visualizer & Samples")

        opts = ttk.Frame(viz)
        opts.pack(fill="x", pady=(0, 4))
        for text, var in (
            ("RSSI", self.plot_dbm_var),
            ("RSRP", self.plot_rsrp_var),
            ("RSRQ", self.plot_rsrq_var),
            ("Thresholds", self.plot_thresholds_var),
            ("Autoscale", self.plot_autoscale_var),
            ("Pause Chart", self.pause_chart_var),
        ):
            ttk.Checkbutton(opts, text=text, variable=var, command=self._redraw_chart).pack(side="left", padx=(0, 10))
        ttk.Label(opts, textvariable=self.summary_var).pack(side="right")

        legend = ttk.Frame(viz)
        legend.pack(fill="x", pady=(0, 4))
        for label, color in (
            ("RSSI", "#38bdf8"),
            ("RSRP", "#34d399"),
            ("RSRQ", "#fbbf24"),
            ("Band Δ", "#f97316"),
            ("≥-80", "#10b981"),
            ("-95", "#f59e0b"),
            ("≤-110", "#ef4444"),
        ):
            swatch = tk.Canvas(legend, width=14, height=10, highlightthickness=0)
            swatch.create_rectangle(0, 2, 14, 8, fill=color, outline="")
            swatch.pack(side="left", padx=(0, 3))
            ttk.Label(legend, text=label, font=("TkDefaultFont", 8)).pack(side="left", padx=(0, 10))

        self.chart = SignalChart(viz, height=230)
        self.chart.pack(fill="x", pady=(0, 8))

        filt = ttk.Frame(viz)
        filt.pack(fill="x", pady=(0, 4))
        ttk.Label(filt, text="Filter:").pack(side="left")
        ent = ttk.Entry(filt, textvariable=self.filter_var, width=28)
        ent.pack(side="left", padx=(6, 6))
        ent.bind("<KeyRelease>", lambda _e: self._rebuild_tree())
        ttk.Button(filt, text="Reset", command=self._reset_filter).pack(side="left")
        ttk.Label(filt, textvariable=self.best_var, font=("TkFixedFont", 9)).pack(side="right")

        cols = ("time", "src", "active", "shift", "dbm", "rsrp", "rsrq", "sinr", "csq", "ber", "rating", "reg", "allowed")
        self.tree = ttk.Treeview(viz, columns=cols, show="headings", height=10)
        widths = {
            "time": 72, "src": 64, "active": 64, "shift": 48, "dbm": 62, "rsrp": 68, "rsrq": 62,
            "sinr": 58, "csq": 46, "ber": 42, "rating": 80, "reg": 140, "allowed": 155,
        }
        for col in cols:
            self.tree.heading(col, text=col.upper())
            self.tree.column(col, width=widths[col], anchor="w")

        scroll = ttk.Scrollbar(viz, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=scroll.set)
        self.tree.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")

        info_tab = ttk.Frame(tabs, padding=10)
        tabs.add(info_tab, text="Modem Info")

        info_top = ttk.Frame(info_tab)
        info_top.pack(fill="x", pady=(0, 8))
        self.refresh_info_btn = ttk.Button(info_top, text="Refresh Info", command=self.read_info)
        self.refresh_info_btn.pack(side="left")

        grid = ttk.Frame(info_tab)
        grid.pack(fill="x", pady=(0, 8))
        self.info_vars = {
            k: tk.StringVar(value="—")
            for k in ("Manufacturer", "Model", "Firmware", "IMEI", "Operator", "Active Band", "SINR", "Allowed Bands", "Sources")
        }
        for i, (label, var) in enumerate(self.info_vars.items()):
            ttk.Label(grid, text=f"{label}:", width=18).grid(row=i, column=0, sticky="w", pady=2)
            ttk.Label(grid, textvariable=var, font=("TkFixedFont", 9)).grid(row=i, column=1, sticky="w", pady=2)

        self.raw_info = tk.Text(info_tab, height=12, state="disabled", wrap="word", font=("TkFixedFont", 9))
        self.raw_info.pack(fill="both", expand=True)

        footer = ttk.Frame(outer)
        footer.pack(fill="x", pady=(6, 0))
        ttk.Label(footer, textvariable=self.status_var).pack(side="left")
        self.tool_label = ttk.Label(footer, text="")
        self.tool_label.pack(side="right")

    def show_help(self) -> None:
        win = tk.Toplevel(self.root)
        win.title(f"{APP_TITLE} · Help")
        win.geometry("640x400")
        win.transient(self.root)
        frame = ttk.Frame(win, padding=12)
        frame.pack(fill="both", expand=True)
        text = tk.Text(frame, wrap="word", font=("TkFixedFont", 9))
        text.insert("1.0", HELP_TEXT)
        text.configure(state="disabled")
        text.pack(fill="both", expand=True)
        ttk.Button(win, text="Close", command=win.destroy).pack(pady=(8, 0))

    def show_about(self) -> None:
        win = tk.Toplevel(self.root)
        win.title(f"About · {APP_TITLE}")
        win.geometry("460x190")
        win.resizable(False, False)
        win.transient(self.root)
        frame = ttk.Frame(win, padding=16)
        frame.pack(fill="both", expand=True)
        ttk.Label(frame, text=APP_TITLE, font=("TkDefaultFont", 12, "bold")).pack(anchor="w")
        ttk.Label(frame, text=LICENSE_LINE).pack(anchor="w", pady=(6, 10))
        link = ttk.Label(frame, text=REPO_URL, cursor="hand2")
        link.pack(anchor="w")
        link.bind("<Button-1>", lambda _e: (self.root.clipboard_clear(), self.root.clipboard_append(REPO_URL), webbrowser.open(REPO_URL)))
        ttk.Button(frame, text="Close", command=win.destroy).pack(side="right", pady=(16, 0))

    def _set_enabled(self, widget: tk.Widget, enabled: bool) -> None:
        widget.state(["!disabled"] if enabled else ["disabled"])

    def _on_mode_change(self) -> None:
        self._refresh_controls()
        if self._can_poll() and not self.scanning:
            self.read_info()

    def _refresh_controls(self) -> None:
        mode = self.mode_var.get()
        use_at = self._uses_at()
        use_web = self._uses_web()
        at_ok = self._at_ready()
        can_poll = self._can_poll()
        has_samples = len(self.samples) > 0
        lock_session = self.scanning or self.poll_inflight

        at_status = f"AT: {self.tool_path}" if at_ok else "AT: not found"
        if mode == MODE_HYBRID:
            self.mode_info_var.set(f"Hybrid (cross-checks AT + Web UI; falls back if one fails) · {at_status}")
        elif mode == MODE_AT:
            self.mode_info_var.set(f"AT Commands only (no Web band/SINR) · {at_status}")
        else:
            self.mode_info_var.set("Web UI only (no AT RSRP/RSRQ/reg/allowed bands)")

        self.tool_label.configure(text=f"Mode: {mode} | {at_status if use_at else 'AT off'}")

        self.toggle_btn.configure(text="Stop Scan" if self.scanning else "Start Scan")
        self._set_enabled(self.toggle_btn, can_poll or self.scanning)
        self._set_enabled(self.once_btn, can_poll and not self.poll_inflight)
        self._set_enabled(self.refresh_info_btn, can_poll and not self.info_inflight)
        self._set_enabled(self.record_chk, can_poll or self.record_var.get())

        self._set_enabled(self.mode_combo, not lock_session)
        self._set_enabled(self.device_combo, use_at and not lock_session)
        self._set_enabled(self.rescan_btn, use_at and not lock_session)
        self._set_enabled(self.browse_tool_btn, use_at and not lock_session)
        self._set_enabled(self.host_entry, use_web and not lock_session)
        self._set_enabled(self.clear_btn, not lock_session)

        self._set_enabled(self.jump_best_btn, self.best_sample is not None)
        self._set_enabled(self.export_btn, has_samples)
        self._set_enabled(self.csv_entry, not self.record_var.get())
        self._set_enabled(self.csv_browse_btn, not self.record_var.get())

        if not can_poll and not self.scanning:
            self.status_var.set("Select an AT binary (for AT/Hybrid) or enter a Web UI host.")

    def _startup_read(self) -> None:
        if self._can_poll():
            self.read_info()

    def _interval_ms(self) -> int:
        try:
            return max(1000, int(self.interval_var.get().rstrip("s")) * 1000)
        except ValueError:
            return 2000

    def _redraw_chart(self) -> None:
        if self.pause_chart_var.get():
            return
        self.chart.set_data(
            list(self.samples),
            show_dbm=self.plot_dbm_var.get(),
            show_rsrp=self.plot_rsrp_var.get(),
            show_rsrq=self.plot_rsrq_var.get(),
            show_thresholds=self.plot_thresholds_var.get(),
            autoscale=self.plot_autoscale_var.get(),
        )

    def rescan_devices(self) -> None:
        self.device_combo.configure(values=detect_serial_devices())

    def browse_tool(self) -> None:
        path = filedialog.askopenfilename(title="Select AT helper binary", initialdir=HERE)
        if not path:
            return
        if not is_executable(path):
            messagebox.showerror("Not executable", f"{path} is not executable.")
            return
        self.tool_path = os.path.abspath(path)
        self._refresh_controls()
        if self._can_poll():
            self.read_info()

    def choose_csv(self) -> None:
        path = filedialog.asksaveasfilename(title="Save Signal CSV", defaultextension=".csv", filetypes=[("CSV files", "*.csv")])
        if path:
            self.csv_path_var.set(path)

    def _toggle_recording(self) -> None:
        if self.record_var.get():
            path = Path(self.csv_path_var.get().strip())
            try:
                path.parent.mkdir(parents=True, exist_ok=True)
                new_file = not path.exists() or path.stat().st_size == 0
                self._csv_file = path.open("a", newline="", encoding="utf-8")
                self._csv_writer = csv.writer(self._csv_file)
                if new_file:
                    self._csv_writer.writerow([
                        "timestamp", "epoch", "source_mode", "active_band", "band_changed",
                        "dbm", "rsrp", "rsrq", "sinr", "csq", "ber", "rating",
                        "reg_code", "reg_text", "allowed_bands", "accuracy_note",
                    ])
            except OSError as exc:
                self.record_var.set(False)
                messagebox.showerror("CSV Error", str(exc))
        else:
            self._close_csv()
        self._refresh_controls()

    def _close_csv(self) -> None:
        if self._csv_file is not None:
            try:
                self._csv_file.close()
            except OSError:
                pass
            self._csv_file = None
            self._csv_writer = None

    def _drain_results(self) -> None:
        try:
            while True:
                fn, args = self.results.get_nowait()
                fn(*args)
        except queue.Empty:
            pass
        self.root.after(100, self._drain_results)

    def read_info(self) -> None:
        client = self._client()
        if client is None or self.info_inflight:
            return
        self.info_inflight = True
        self._refresh_controls()
        self.status_var.set("Reading modem info…")

        def worker() -> None:
            try:
                info = client.read_info()
            except Exception as exc:
                self.results.put((self._on_info_error, (exc,)))
            else:
                self.results.put((self._on_info, (info,)))

        threading.Thread(target=worker, daemon=True).start()

    def _on_info_error(self, exc: Exception) -> None:
        self.info_inflight = False
        self._refresh_controls()
        self.status_var.set(f"Info read failed ({exc})")

    def _on_info(self, info: ModemInfo) -> None:
        self.info_inflight = False
        self._refresh_controls()
        self.last_info = info
        allowed_str = format_bands(info.allowed_bands)
        self.allowed_cache = allowed_str
        self.allowed_bands_var.set(f"Allowed: {allowed_str}")
        self.kpi_active_band.set(info.active_band)
        self.kpi_sinr.set(info.sinr)
        if info.active_band != "—":
            self.last_active_band = info.active_band

        src_parts = []
        if info.at_available:
            src_parts.append("AT")
        if info.web_available:
            src_parts.append("Web UI")

        self.info_vars["Manufacturer"].set(info.manufacturer)
        self.info_vars["Model"].set(info.model)
        self.info_vars["Firmware"].set(info.sw_version)
        self.info_vars["IMEI"].set(mask_imei(info.imei) if self.redact_imei_var.get() else info.imei)
        self.info_vars["Operator"].set(info.operator)
        self.info_vars["Active Band"].set(info.active_band)
        self.info_vars["SINR"].set(info.sinr)
        self.info_vars["Allowed Bands"].set(allowed_str)
        self.info_vars["Sources"].set(" + ".join(src_parts) if src_parts else "None")

        self.raw_info.configure(state="normal")
        self.raw_info.delete("1.0", "end")
        self.raw_info.insert("1.0", info.raw_dump)
        self.raw_info.configure(state="disabled")
        self.status_var.set("Modem info updated")

    def scan_once(self) -> None:
        client = self._client()
        if client is None or self.poll_inflight:
            return
        self.poll_inflight = True
        self._refresh_controls()
        self.total_polls += 1
        if not self.scanning:
            self.status_var.set("Polling…")

        def worker() -> None:
            try:
                sample = client.poll_signal(allowed_cache=self.allowed_cache)
            except Exception as exc:
                self.results.put((self._on_poll_error, (exc,)))
            else:
                self.results.put((self._on_sample, (sample,)))

        threading.Thread(target=worker, daemon=True).start()

    def _on_poll_error(self, exc: Exception) -> None:
        self.poll_inflight = False
        self.failed_polls += 1
        self._refresh_controls()
        self._update_kpis(None)
        self.status_var.set(f"Poll failed ({exc})")

    def toggle_scan(self) -> None:
        if not self._can_poll() and not self.scanning:
            messagebox.showwarning("Source unavailable", "Check your mode and connection settings.")
            return
        self.scanning = not self.scanning
        self._refresh_controls()
        if self.scanning:
            self.status_var.set(f"Scanning ({self.interval_var.get()})")
            self.scan_once()
        else:
            self.status_var.set("Paused")

    def _scan_tick(self) -> None:
        if self.scanning and not self.poll_inflight and self._can_poll():
            self.scan_once()
        self.root.after(self._interval_ms(), self._scan_tick)

    def _on_sample(self, sample: SignalSample) -> None:
        self.poll_inflight = False

        if self.last_reg_code is not None and sample.reg_code is not None and sample.reg_code != self.last_reg_code:
            self.reg_changes += 1
        if sample.reg_code is not None:
            self.last_reg_code = sample.reg_code

        prev_band = self.last_active_band
        if sample.active_band and sample.active_band != "—":
            if prev_band is not None and sample.active_band != prev_band:
                sample.band_changed = True
                self.band_changes += 1
            self.last_active_band = sample.active_band

        if sample.allowed_bands and sample.allowed_bands != "—":
            self.allowed_cache = sample.allowed_bands
            self.allowed_bands_var.set(f"Allowed: {sample.allowed_bands}")

        if sample.dbm is not None or sample.rsrp is not None:
            if self.best_sample is None or sample.score > self.best_sample.score:
                self.best_sample = sample
                metric = f"{sample.rsrp:.1f} dBm RSRP" if sample.rsrp is not None else f"{sample.dbm} dBm"
                self.best_var.set(f"Best: {metric} @ {sample.timestamp} ({sample.active_band})")

        self.samples.append(sample)

        if self._csv_writer is not None and self._csv_file is not None:
            try:
                self._csv_writer.writerow([
                    sample.timestamp, f"{sample.epoch:.3f}", sample.source_mode, sample.active_band,
                    "1" if sample.band_changed else "0",
                    "" if sample.dbm is None else sample.dbm,
                    "" if sample.rsrp is None else sample.rsrp,
                    "" if sample.rsrq is None else sample.rsrq,
                    sample.sinr,
                    "" if sample.csq_raw is None else sample.csq_raw,
                    "" if sample.ber is None else sample.ber,
                    sample.rating,
                    "" if sample.reg_code is None else sample.reg_code,
                    sample.reg_text, sample.allowed_bands, sample.accuracy_note,
                ])
                self._csv_file.flush()
            except OSError:
                pass

        self._rebuild_tree()
        self._redraw_chart()
        self._update_kpis(sample)
        self._refresh_controls()
        change_note = f" · Band {prev_band}->{sample.active_band}" if sample.band_changed else ""
        self.status_var.set(f"[{sample.source_mode}] {sample.active_band}{change_note} · {sample.accuracy_note} · {sample.timestamp}")

    def jump_to_best(self) -> None:
        if self.best_sample is None:
            return
        iid = self.sample_iids.get(id(self.best_sample))
        if iid and self.tree.exists(iid):
            self.tree.selection_set(iid)
            self.tree.see(iid)
            self.tree.focus(iid)

    def _matches_filter(self, s: SignalSample, query: str) -> bool:
        if not query:
            return True
        hay = f"{s.timestamp} {s.source_mode} {s.active_band} {s.dbm} {s.rsrp} {s.rsrq} {s.sinr} {s.rating} {s.reg_text} {s.allowed_bands}".lower()
        return query in hay

    def _rebuild_tree(self) -> None:
        q = self.filter_var.get().strip().lower()
        self.tree.delete(*self.tree.get_children())
        self.sample_iids.clear()
        for s in reversed(list(self.samples)[-300:]):
            if not self._matches_filter(s, q):
                continue
            iid = self.tree.insert(
                "",
                "end",
                values=(
                    s.timestamp, s.source_mode, s.active_band or "—", "Δ" if s.band_changed else "",
                    "—" if s.dbm is None else f"{s.dbm}",
                    "—" if s.rsrp is None else f"{s.rsrp:.1f}",
                    "—" if s.rsrq is None else f"{s.rsrq:.1f}",
                    s.sinr or "—",
                    "—" if s.csq_raw is None else s.csq_raw,
                    "—" if s.ber is None else s.ber,
                    s.rating, s.reg_text, s.allowed_bands or "—",
                ),
            )
            self.sample_iids[id(s)] = iid

    def _reset_filter(self) -> None:
        self.filter_var.set("")
        self._rebuild_tree()

    def _update_kpis(self, latest: SignalSample | None) -> None:
        if latest is not None:
            self.kpi_active_band.set(latest.active_band or "—")
            self.kpi_rssi.set("—" if latest.dbm is None else f"{latest.dbm} dBm")
            self.kpi_rsrp.set("—" if latest.rsrp is None else f"{latest.rsrp:.1f} dBm")
            self.kpi_rsrq.set("—" if latest.rsrq is None else f"{latest.rsrq:.1f} dB")
            self.kpi_sinr.set(f"{latest.sinr} dB" if latest.sinr else "—")
            self.kpi_quality.set(latest.rating)

        loss = (self.failed_polls / self.total_polls * 100.0) if self.total_polls else 0.0
        self.kpi_loss.set(f"{loss:.0f}%")

        dbms = [float(s.dbm) for s in self.samples if s.dbm is not None]
        jitter = "—"
        if len(dbms) >= 2:
            mean = sum(dbms) / len(dbms)
            jitter = f"{math.sqrt(sum((x - mean) ** 2 for x in dbms) / len(dbms)):.1f} dB"
        self.summary_var.set(f"Samples: {len(self.samples)}  Jitter: {jitter}  Reg Δ: {self.reg_changes}  Band Δ: {self.band_changes}")

    def export_json(self) -> None:
        if not self.samples:
            return
        path = filedialog.asksaveasfilename(title="Export Session JSON", defaultextension=".json", filetypes=[("JSON files", "*.json")])
        if not path:
            return
        info_dict = asdict(self.last_info) if self.last_info else None
        if info_dict is not None and self.redact_imei_var.get():
            info_dict["imei"] = mask_imei(info_dict.get("imei", ""))
        payload = {
            "exported_at": datetime.now().isoformat(),
            "mode": self.mode_var.get(),
            "device": self.device_var.get().strip() if self._uses_at() else None,
            "host": self.host_var.get().strip() if self._uses_web() else None,
            "imei_redacted": self.redact_imei_var.get(),
            "modem_info": info_dict,
            "best_sample": asdict(self.best_sample) if self.best_sample else None,
            "stats": {
                "total_polls": self.total_polls,
                "failed_polls": self.failed_polls,
                "reg_changes": self.reg_changes,
                "band_changes": self.band_changes,
            },
            "samples": [asdict(s) for s in self.samples],
        }
        Path(path).write_text(json.dumps(payload, indent=2), encoding="utf-8")

    def clear_history(self) -> None:
        self.samples.clear()
        self.sample_iids.clear()
        self.best_sample = None
        self.total_polls = 0
        self.failed_polls = 0
        self.reg_changes = 0
        self.band_changes = 0
        self.last_reg_code = None
        self.last_active_band = None
        self.kpi_rssi.set("—")
        self.kpi_rsrp.set("—")
        self.kpi_rsrq.set("—")
        self.kpi_sinr.set("—")
        self.kpi_quality.set("—")
        self.kpi_loss.set("0%")
        self.best_var.set("Best: —")
        self._rebuild_tree()
        self._redraw_chart()
        self._update_kpis(None)
        self._refresh_controls()
        self.status_var.set("Cleared")

    def _on_close(self) -> None:
        self.scanning = False
        self._close_csv()
        self.root.destroy()


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=APP_TITLE)
    parser.add_argument("--tool", metavar="PATH", help="path to AT helper binary")
    parser.add_argument("--device", default=DEFAULT_DEVICE, help=f"serial port (default: {DEFAULT_DEVICE})")
    parser.add_argument("--host", default=DEFAULT_HOST, help=f"modem Web UI URL (default: {DEFAULT_HOST})")
    args = parser.parse_args(argv)
    if args.tool:
        args.tool = os.path.abspath(os.path.expanduser(args.tool))
        if not is_executable(args.tool):
            parser.error(f"--tool is not executable: {args.tool}")
    return args


def main(argv: list[str] | None = None) -> None:
    args = parse_args(argv)
    tool = args.tool or find_tool()
    root = tk.Tk()
    ScannerApp(root, tool, args.device, args.host)
    root.mainloop()


if __name__ == "__main__":
    main()
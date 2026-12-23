import ctypes
import ctypes.wintypes as wt
import glob
import hashlib
import json
import math
import os
import random
import re
import subprocess
import sys
import threading
import time
import tkinter as tk
import urllib.request
from typing import Any, Callable, Optional

GITHUB_RAW_BASE = "https://raw.githubusercontent.com/bryzxc1/SongzaALTS-Portable/main"
ROALT_EXE = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Programs", "RoALT", "RoALT.exe")
ROBLOX_SETTINGS_XML = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Roblox", "GlobalBasicSettings_13.xml")
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
TEAMS_MAP_FILE = os.path.join(BASE_DIR, "songza_teams.json")
SETTINGS_FILE = os.path.join(BASE_DIR, "songza_settings.json")
PID_FILE = os.path.join(BASE_DIR, "songza.pid")
CREATE_NO_WINDOW = 0x08000000

DEFAULT_HOTKEYS = {
    "show_all": "Ctrl+Alt+S",
    "hide_all": "Ctrl+Alt+H",
    "align_all": "Ctrl+Alt+T",
    "micro_align": "Ctrl+Alt+M",
}


def clamp_roalt_fps(fps: int) -> int:
    # RoALT MCP only accepts 0 (off) or 5-360; clamping 1-4 to 5 stops launch errors and overrides RoALT's 60 FPS cap.
    if fps <= 0:
        return 0
    return max(5, min(360, fps))


def clamp_headless_interval(seconds: int) -> int:
    return max(2, min(120, int(seconds)))


def calc_staggered_afk_interval(hwnd: int, seq: int, base_s: float = 480.0) -> float:
    """Deterministic per-window distinct keep-alive cadence (5m–10m), guaranteed 2+ pulses per 20m Roblox idle window."""
    min_s = max(240.0, base_s * 0.65)
    max_s = min(660.0, base_s * 1.25)
    h_win = (int(hwnd) * 2654435761) & 0xFFFFFFFF
    win_base = 330.0 + (h_win % 241)  # 241 distinct per-window base intervals (5m30s..9m30s)
    h_cyc = (((int(hwnd) ^ ((int(seq) + 1) * 0x9E3779B9)) * 2246822519) & 0xFFFFFFFF)
    drift = (h_cyc % 37) - 18  # -18s..+18s per-cycle drift so same window isn't a flat metronome
    return max(min_s, min(max_s, win_base + drift))


def schedule_distinct_due_ts(
    hwnd: int,
    seq: int,
    now: float,
    existing_due: dict[int, float],
    initial: bool = False,
    total_windows: int = 1,
    min_lead_s: float = 45.0,
    base_s: float = 480.0,
) -> float:
    """Assign a trigger timestamp guaranteed not to collide with any other window's scheduled trigger."""
    n = max(1, int(total_windows))
    lo = now + min_lead_s
    cap_hi = now + min(660.0, base_s * 1.25)
    min_gap = max(3.0, min(14.0, (cap_hi - lo) / max(1, 2 * n)))
    if initial:
        spread = min(cap_hi - lo, max(60.0, n * min_gap * 1.6))
        phase = (((int(hwnd) * 2654435761) & 0xFFFFFFFF) % 1000) / 1000.0
        target = lo + phase * spread
    else:
        target = now + calc_staggered_afk_interval(hwnd, seq, base_s)
    target = max(lo, min(cap_hi, target))

    others = sorted(t for h, t in existing_due.items() if h != hwnd)
    if all(abs(target - ot) >= min_gap for ot in others):
        return target

    # Find all open intervals in [lo, cap_hi] that keep >= min_gap from every other window
    candidates: list[tuple[float, float]] = []
    if others:
        if others[0] - lo >= min_gap:
            candidates.append((lo, others[0] - min_gap))
        for i in range(len(others) - 1):
            a, b = others[i] + min_gap, others[i + 1] - min_gap
            if b >= a:
                candidates.append((a, b))
        if cap_hi - others[-1] >= min_gap:
            candidates.append((others[-1] + min_gap, cap_hi))
    if candidates:
        # Pick the point inside a valid gap closest to our desired target
        best_pt = target
        best_dist = float("inf")
        for a, b in candidates:
            pt = max(a, min(b, target))
            dist = abs(pt - target)
            if dist < best_dist:
                best_dist = dist
                best_pt = pt
        return best_pt
    if others:
        # Fallback for 100+ windows: place at midpoint of the widest existing gap
        edges = [lo] + others + [cap_hi]
        best_i = max(range(len(edges) - 1), key=lambda i: edges[i + 1] - edges[i])
        return (edges[best_i] + edges[best_i + 1]) * 0.5
    return target


def build_human_afk_plan(
    hwnd: int,
    seq: int,
    min_hold_s: float = 0.14,
    session_salt: int = 0,
) -> dict[str, Any]:
    """Build a safe, non-identical in-place keep-alive plan (varied camera glances & mouse drift, zero WASD movement)."""
    seed = ((int(hwnd) * 1000003) ^ ((int(seq) + 1) * 9176) ^ int(session_salt)) & 0xFFFFFFFF
    rng = random.Random(seed)
    base_h = max(0.14, float(min_hold_s))

    def _hold(lo: float, hi: float) -> float:
        return round(max(base_h, rng.uniform(lo, hi)), 3)

    VK_RIGHT, SCAN_R = 0x27, 0x4D
    VK_LEFT, SCAN_L = 0x25, 0x4B
    VK_F13, SCAN_F13 = 0x7C, 0x64

    styles = ("cam_right", "cam_left", "glance_rl", "glance_lr", "double_nudge")
    style = styles[(int(seq) + (seed % len(styles))) % len(styles)]

    # Each step: (vk, scan, extended, hold_s, post_pause_s)
    steps: list[tuple[int, int, bool, float, float]] = []
    if style == "cam_right":
        steps.append((VK_RIGHT, SCAN_R, True, _hold(0.18, 0.56), round(rng.uniform(0.08, 0.22), 3)))
    elif style == "cam_left":
        steps.append((VK_LEFT, SCAN_L, True, _hold(0.18, 0.56), round(rng.uniform(0.08, 0.22), 3)))
    elif style == "glance_rl":
        steps.append((VK_RIGHT, SCAN_R, True, _hold(0.20, 0.52), round(rng.uniform(0.10, 0.34), 3)))
        steps.append((VK_LEFT, SCAN_L, True, _hold(0.16, 0.44), round(rng.uniform(0.07, 0.18), 3)))
    elif style == "glance_lr":
        steps.append((VK_LEFT, SCAN_L, True, _hold(0.20, 0.52), round(rng.uniform(0.10, 0.34), 3)))
        steps.append((VK_RIGHT, SCAN_R, True, _hold(0.16, 0.44), round(rng.uniform(0.07, 0.18), 3)))
    else:
        vk, sc = (VK_RIGHT, SCAN_R) if rng.random() < 0.5 else (VK_LEFT, SCAN_L)
        steps.append((vk, sc, True, _hold(0.16, 0.36), round(rng.uniform(0.12, 0.36), 3)))
        steps.append((vk, sc, True, _hold(0.15, 0.32), round(rng.uniform(0.07, 0.16), 3)))

    # Subtle F13 safety tap (harmless key) with varied timing so camera-locked games still reset idle 100%
    f13_hold = _hold(0.14, 0.26)
    pt_count = rng.randint(2, 4)
    mouse_offsets = [(rng.randint(-34, 34), rng.randint(-22, 22)) for _ in range(pt_count)]
    return {
        "style": style,
        "steps": steps,
        "f13": (VK_F13, SCAN_F13, False, f13_hold),
        "mouse_offsets": mouse_offsets,
    }


def check_and_apply_update(timeout: float = 5.0) -> tuple[bool, str]:
    """Download latest roalt_overlay.py & Launch_SongzaALTS.bat from GitHub main with SHA-256 & syntax verification.
    Never modifies local songza_settings.json or songza_teams.json. Returns (updated: bool, message: str)."""
    def _fetch(rel_name: str) -> bytes:
        url = f"{GITHUB_RAW_BASE}/{rel_name}?t={int(time.time())}"
        req = urllib.request.Request(url, headers={"User-Agent": "SongzaALTS-Updater/1.0", "Cache-Control": "no-cache"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if getattr(resp, "status", 200) != 200:
                raise RuntimeError(f"HTTP {resp.status}")
            return resp.read()

    def _norm_sha(data: bytes) -> str:
        return hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest()

    updated_files: list[str] = []
    try:
        # 1. Fetch and validate roalt_overlay.py first (atomic replace only if valid Python!)
        remote_py = _fetch("roalt_overlay.py")
        src_text = remote_py.decode("utf-8")
        if "class SongzaAltsApp" not in src_text or len(src_text) < 20000:
            return (False, "Invalid remote payload")
        compile(src_text, "roalt_overlay.py", "exec")

        py_path = os.path.abspath(__file__)
        local_py = open(py_path, "rb").read() if os.path.exists(py_path) else b""
        if _norm_sha(remote_py) != _norm_sha(local_py):
            tmp_py = py_path + ".update.tmp"
            with open(tmp_py, "wb") as f:
                f.write(remote_py)
            os.replace(tmp_py, py_path)
            updated_files.append("roalt_overlay.py")

        # 2. Also sync Launch_SongzaALTS.bat if changed
        try:
            remote_bat = _fetch("Launch_SongzaALTS.bat")
            bat_text = remote_bat.decode("utf-8", errors="ignore")
            if "roalt_overlay.py" in bat_text:
                bat_path = os.path.join(BASE_DIR, "Launch_SongzaALTS.bat")
                local_bat = open(bat_path, "rb").read() if os.path.exists(bat_path) else b""
                if _norm_sha(remote_bat) != _norm_sha(local_bat):
                    tmp_bat = bat_path + ".update.tmp"
                    with open(tmp_bat, "wb") as f:
                        f.write(remote_bat)
                    os.replace(tmp_bat, bat_path)
                    updated_files.append("Launch_SongzaALTS.bat")
        except Exception:
            pass

        # 3. Also sync songza_icon.ico if changed
        ico_updated = False
        try:
            remote_ico = _fetch("songza_icon.ico")
            if len(remote_ico) > 1000 and remote_ico[:4] == b"\x00\x00\x01\x00":
                ico_path = os.path.join(BASE_DIR, "songza_icon.ico")
                local_ico = open(ico_path, "rb").read() if os.path.exists(ico_path) else b""
                if remote_ico != local_ico:
                    tmp_ico = ico_path + ".update.tmp"
                    with open(tmp_ico, "wb") as f:
                        f.write(remote_ico)
                    os.replace(tmp_ico, ico_path)
                    updated_files.append("songza_icon.ico")
                    ico_updated = True
        except Exception:
            pass

        # Refresh existing Desktop shortcut automatically if icon updated or missing custom icon
        if ico_updated:
            try:
                create_desktop_shortcut()
            except Exception:
                pass

        if updated_files:
            return (True, f"Updated ({', '.join(updated_files)})")
        return (False, "Already up to date")
    except Exception as exc:
        return (False, f"Update skipped: {str(exc)[:34]}")


def _trim_process_ram(pid: int) -> bool:
    if not pid or pid <= 0:
        return False
    k32 = ctypes.windll.kernel32
    k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
    k32.OpenProcess.restype = wt.HANDLE
    k32.SetProcessWorkingSetSize.argtypes = [wt.HANDLE, ctypes.c_size_t, ctypes.c_size_t]
    k32.SetProcessWorkingSetSize.restype = wt.BOOL
    k32.CloseHandle.argtypes = [wt.HANDLE]
    k32.CloseHandle.restype = wt.BOOL
    h = k32.OpenProcess(0x0100 | 0x1000, False, int(pid))  # PROCESS_SET_QUOTA | PROCESS_QUERY_LIMITED_INFORMATION
    if not h:
        return False
    try:
        return bool(k32.SetProcessWorkingSetSize(h, ctypes.c_size_t(-1), ctypes.c_size_t(-1)))
    except Exception:
        return False
    finally:
        k32.CloseHandle(h)


def _set_process_headless_perf(pid: int, enable: bool, trim_ram: bool = False, below_normal: bool = True) -> bool:
    """Apply/revert OS-level Win11 Efficiency Mode (EcoQoS + BELOW_NORMAL/IDLE priority) and optional RAM trim.
    Uses BELOW_NORMAL by default so background Roblox Lua scripts (e.g. Auto Summon) never starve or freeze."""
    if not pid or pid <= 0:
        return False
    k32 = ctypes.windll.kernel32
    k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
    k32.OpenProcess.restype = wt.HANDLE
    k32.SetPriorityClass.argtypes = [wt.HANDLE, wt.DWORD]
    k32.SetPriorityClass.restype = wt.BOOL
    k32.CloseHandle.argtypes = [wt.HANDLE]
    k32.CloseHandle.restype = wt.BOOL

    # PROCESS_SET_INFORMATION | PROCESS_SET_QUOTA | PROCESS_QUERY_LIMITED_INFORMATION
    h = k32.OpenProcess(0x0200 | 0x0100 | 0x1000, False, int(pid))
    if not h:
        return False
    ok = False
    try:
        # BELOW_NORMAL (0x4000) + EcoQoS lowers power/clocks on E-cores without starving Roblox Lua Heartbeat!
        prio = (0x00004000 if below_normal else 0x00000040) if enable else 0x00000020
        ok = bool(k32.SetPriorityClass(h, prio))
        # Win10 1709+ / Win11 EcoQoS (ProcessPowerThrottling = 4)
        try:
            class _POWER_THROTTLING_STATE(ctypes.Structure):
                _fields_ = [("Version", wt.ULONG), ("ControlMask", wt.ULONG), ("StateMask", wt.ULONG)]

            st = _POWER_THROTTLING_STATE(1, 1, 1 if enable else 0)
            k32.SetProcessInformation.argtypes = [wt.HANDLE, wt.INT, ctypes.c_void_p, wt.DWORD]
            k32.SetProcessInformation.restype = wt.BOOL
            k32.SetProcessInformation(h, 4, ctypes.byref(st), ctypes.sizeof(st))
        except Exception:
            pass
        if enable and trim_ram:
            try:
                k32.SetProcessWorkingSetSize.argtypes = [wt.HANDLE, ctypes.c_size_t, ctypes.c_size_t]
                k32.SetProcessWorkingSetSize.restype = wt.BOOL
                k32.SetProcessWorkingSetSize(h, ctypes.c_size_t(-1), ctypes.c_size_t(-1))
            except Exception:
                pass
        return ok
    except Exception:
        return ok
    finally:
        k32.CloseHandle(h)


class _HeadlessCpuLimiter:
    """OS-level Win32 nested Job Object Hard CPU Cap per headless PID (zero binary patching, never kills on close)."""

    class _CPU_RATE_INFO(ctypes.Structure):
        _fields_ = [("ControlFlags", wt.DWORD), ("CpuRate", wt.DWORD)]

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._jobs: dict[int, int] = {}
        k32 = ctypes.windll.kernel32
        k32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
        k32.CreateJobObjectW.restype = wt.HANDLE
        k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
        k32.OpenProcess.restype = wt.HANDLE
        k32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
        k32.AssignProcessToJobObject.restype = wt.BOOL
        k32.SetInformationJobObject.argtypes = [wt.HANDLE, wt.INT, ctypes.c_void_p, wt.DWORD]
        k32.SetInformationJobObject.restype = wt.BOOL
        k32.CloseHandle.argtypes = [wt.HANDLE]
        k32.CloseHandle.restype = wt.BOOL

    def set_cap(self, pid: int, cap_pct: Optional[int]) -> bool:
        """Apply a hard CPU % cap (1-100) or remove it (None) for a PID."""
        if not pid or pid <= 0:
            return False
        k32 = ctypes.windll.kernel32
        with self._lock:
            job = self._jobs.get(int(pid))
            if cap_pct is None:
                if not job:
                    return True
                try:
                    info = self._CPU_RATE_INFO(0, 0)
                    return bool(k32.SetInformationJobObject(job, 15, ctypes.byref(info), ctypes.sizeof(info)))
                except Exception:
                    return False

            pct = max(1, min(100, int(cap_pct)))
            if not job:
                h = k32.OpenProcess(0x0100 | 0x0001 | 0x1000, False, int(pid))  # SET_QUOTA | TERMINATE | QUERY_LIMITED
                if not h:
                    return False
                try:
                    job = k32.CreateJobObjectW(None, None)
                    if not job:
                        return False
                    if not k32.AssignProcessToJobObject(job, h):
                        k32.CloseHandle(job)
                        return False
                    self._jobs[int(pid)] = int(job)
                finally:
                    k32.CloseHandle(h)
            try:
                # JOB_OBJECT_CPU_RATE_CONTROL_ENABLE (0x1) | JOB_OBJECT_CPU_RATE_CONTROL_HARD_CAP (0x4)
                info = self._CPU_RATE_INFO(0x1 | 0x4, pct * 100)
                return bool(k32.SetInformationJobObject(job, 15, ctypes.byref(info), ctypes.sizeof(info)))
            except Exception:
                return False

    def prune(self, live_pids: set[int]) -> None:
        k32 = ctypes.windll.kernel32
        with self._lock:
            for pid in list(self._jobs.keys()):
                if pid not in live_pids:
                    job = self._jobs.pop(pid, None)
                    if job:
                        try:
                            k32.CloseHandle(job)
                        except Exception:
                            pass

    def clear_all(self) -> None:
        k32 = ctypes.windll.kernel32
        with self._lock:
            for job in self._jobs.values():
                try:
                    info = self._CPU_RATE_INFO(0, 0)
                    k32.SetInformationJobObject(job, 15, ctypes.byref(info), ctypes.sizeof(info))
                    k32.CloseHandle(job)
                except Exception:
                    pass
            self._jobs.clear()


class _WINDOWPLACEMENT(ctypes.Structure):
    _fields_ = [
        ("length", wt.UINT),
        ("flags", wt.UINT),
        ("showCmd", wt.UINT),
        ("ptMinPosition", wt.POINT),
        ("ptMaxPosition", wt.POINT),
        ("rcNormalPosition", wt.RECT),
    ]


def create_desktop_shortcut() -> str:
    """Create/refresh a portable SongzaALTS.lnk shortcut with custom songza_icon.ico and flush Windows icon cache."""
    bat_path = os.path.join(BASE_DIR, "Launch_SongzaALTS.bat")
    ico_path = os.path.join(BASE_DIR, "songza_icon.ico")
    if not os.path.exists(ico_path):
        try:
            req = urllib.request.Request(
                f"{GITHUB_RAW_BASE}/songza_icon.ico?t={int(time.time())}",
                headers={"Cache-Control": "no-cache", "User-Agent": "SongzaALTS-Updater"},
            )
            with urllib.request.urlopen(req, timeout=6.0) as resp:
                data = resp.read()
            if len(data) > 1000 and data[:4] == b"\x00\x00\x01\x00":
                with open(ico_path, "wb") as f:
                    f.write(data)
        except Exception:
            pass
    target = bat_path if os.path.exists(bat_path) else sys.executable
    args = "" if os.path.exists(bat_path) else f'"{os.path.abspath(__file__)}"'
    icon_loc = f"{ico_path},0" if os.path.exists(ico_path) else "$env:SystemRoot\\System32\\imageres.dll,109"
    ps = (
        "$ws = New-Object -ComObject WScript.Shell; "
        "$desk = [Environment]::GetFolderPath('Desktop'); "
        "$lnkPath = Join-Path $desk 'SongzaALTS.lnk'; "
        "if (Test-Path $lnkPath) { Remove-Item $lnkPath -Force -ErrorAction SilentlyContinue }; "
        "$lnk = $ws.CreateShortcut($lnkPath); "
        f"$lnk.TargetPath = '{target.replace(chr(39), chr(39)*2)}'; "
        f"$lnk.Arguments = '{args.replace(chr(39), chr(39)*2)}'; "
        f"$lnk.WorkingDirectory = '{BASE_DIR.replace(chr(39), chr(39)*2)}'; "
        "$lnk.WindowStyle = 7; "
        "$lnk.Description = 'SongzaALTS Portable - Roblox Multi-Account & Headless Manager'; "
        f"$lnk.IconLocation = '{icon_loc.replace(chr(39), chr(39)*2)}'; "
        "$lnk.Save()"
    )
    subprocess.check_call(["powershell", "-NoProfile", "-Command", ps], creationflags=CREATE_NO_WINDOW)
    try:
        # SHCNE_ASSOCCHANGED -> tell Windows Explorer to reload Desktop shortcut icon immediately
        ctypes.windll.shell32.SHChangeNotify(0x08000000, 0x0000, None, None)
    except Exception:
        pass
    return "Desktop shortcut created with logo!"


def _set_window_normal_rect(hwnd: int, x: int, y: int, w: int, h: int, preserve_show: bool = True) -> bool:
    """Update a window's restored rcNormalPosition even while minimized/hidden (prevents -32000 coords & screen flash)."""
    try:
        u32 = ctypes.windll.user32
        wp = _WINDOWPLACEMENT()
        wp.length = ctypes.sizeof(_WINDOWPLACEMENT)
        if not u32.GetWindowPlacement(hwnd, ctypes.byref(wp)):
            return False
        if not preserve_show:
            wp.showCmd = 1  # SW_SHOWNORMAL
        wp.rcNormalPosition.left = int(x)
        wp.rcNormalPosition.top = int(y)
        wp.rcNormalPosition.right = int(x + max(120, w))
        wp.rcNormalPosition.bottom = int(y + max(90, h))
        return bool(u32.SetWindowPlacement(hwnd, ctypes.byref(wp)))
    except Exception:
        return False


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_to_hex(rgb: tuple[int, int, int]) -> str:
    return "#{:02x}{:02x}{:02x}".format(
        max(0, min(255, int(rgb[0]))),
        max(0, min(255, int(rgb[1]))),
        max(0, min(255, int(rgb[2]))),
    )


def lerp_color(c1: str, c2: str, t: float) -> str:
    r1, g1, b1 = hex_to_rgb(c1)
    r2, g2, b2 = hex_to_rgb(c2)
    return rgb_to_hex((r1 + (r2 - r1) * t, g1 + (g2 - g1) * t, b1 + (b2 - b1) * t))


def apply_win11_glass(win: tk.Misc) -> None:
    try:
        hwnd = ctypes.windll.user32.GetParent(win.winfo_id()) or win.winfo_id()
        pref = ctypes.c_int(2)  # DWMWCP_ROUND
        ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, 33, ctypes.byref(pref), ctypes.sizeof(pref))
        dark = ctypes.c_int(1)
        ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, 20, ctypes.byref(dark), ctypes.sizeof(dark))
        backdrop = ctypes.c_int(3)  # Acrylic
        ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, 38, ctypes.byref(backdrop), ctypes.sizeof(backdrop))
    except Exception:
        pass


def draw_rounded_rect(
    canvas: tk.Canvas,
    x1: float,
    y1: float,
    x2: float,
    y2: float,
    r: float,
    fill: str,
    outline: str = "",
    width: float = 1,
) -> int:
    r = min(r, max(1, (x2 - x1) / 2), max(1, (y2 - y1) / 2))
    pts = [
        x1 + r, y1,
        x2 - r, y1,
        x2, y1,
        x2, y1 + r,
        x2, y2 - r,
        x2, y2,
        x2 - r, y2,
        x1 + r, y2,
        x1, y2,
        x1, y2 - r,
        x1, y1 + r,
        x1, y1,
    ]
    return canvas.create_polygon(pts, smooth=True, splinesteps=18, fill=fill, outline=outline, width=width)


# ==================== WIN32 GLOBAL HOTKEY MANAGER ====================

MOD_ALT = 0x0001
MOD_CONTROL = 0x0002
MOD_SHIFT = 0x0004
MOD_WIN = 0x0008
MOD_NOREPEAT = 0x4000
WM_HOTKEY = 0x0312
WM_QUIT = 0x0012

SPECIAL_VK = {
    "SPACE": 0x20, "ENTER": 0x0D, "RETURN": 0x0D, "TAB": 0x09, "ESC": 0x1B,
    "INSERT": 0x2D, "DELETE": 0x2E, "HOME": 0x24, "END": 0x23,
    "PGUP": 0x21, "PGDN": 0x22, "UP": 0x26, "DOWN": 0x28, "LEFT": 0x25, "RIGHT": 0x27,
}
for _fn in range(1, 13):
    SPECIAL_VK[f"F{_fn}"] = 0x6F + _fn


def parse_hotkey(combo: str) -> Optional[tuple[int, int]]:
    """Parse 'Ctrl+Alt+S' or 'F8' into (win32_mods, vk_code). Returns None for Off/invalid."""
    s = (combo or "").strip()
    if not s or s.lower() in ("off", "none"):
        return None
    parts = [p.strip().upper() for p in s.split("+") if p.strip()]
    if not parts:
        return None
    mods = MOD_NOREPEAT
    key_tok = parts[-1]
    for m in parts[:-1]:
        if m in ("CTRL", "CONTROL"):
            mods |= MOD_CONTROL
        elif m == "ALT":
            mods |= MOD_ALT
        elif m == "SHIFT":
            mods |= MOD_SHIFT
        elif m in ("WIN", "SUPER"):
            mods |= MOD_WIN
        else:
            return None
    if len(key_tok) == 1 and key_tok.isalnum():
        vk = ord(key_tok)
        return mods, vk
    if key_tok in SPECIAL_VK:
        return mods, SPECIAL_VK[key_tok]
    return None


class GlobalHotkeyManager:
    """Zero-dependency Win32 RegisterHotKey listener running on a background thread."""

    def __init__(self, on_trigger: Callable[[str], None]) -> None:
        self._on_trigger = on_trigger
        self._thread: Optional[threading.Thread] = None
        self._thread_id: int = 0
        self._bindings: dict[str, str] = {}
        self._lock = threading.Lock()

    def set_hotkeys(self, bindings: dict[str, str]) -> list[str]:
        """Restart listener with new bindings; returns list of any combos that failed to register."""
        self.stop()
        self._bindings = dict(bindings)
        failed: list[str] = []
        ready_evt = threading.Event()

        def loop():
            u32 = ctypes.windll.user32
            k32 = ctypes.windll.kernel32
            self._thread_id = k32.GetCurrentThreadId()

            class MSG(ctypes.Structure):
                _fields_ = [
                    ("hwnd", ctypes.c_void_p),
                    ("message", ctypes.c_uint),
                    ("wParam", ctypes.c_size_t),
                    ("lParam", ctypes.c_ssize_t),
                    ("time", ctypes.c_uint),
                    ("pt_x", ctypes.c_long),
                    ("pt_y", ctypes.c_long),
                ]

            # Force message queue creation
            msg = MSG()
            u32.PeekMessageW(ctypes.byref(msg), None, 0, 0, 0)

            id_to_action: dict[int, str] = {}
            hid = 1
            for action, combo in self._bindings.items():
                parsed = parse_hotkey(combo)
                if not parsed:
                    continue
                mods, vk = parsed
                if u32.RegisterHotKey(None, hid, mods, vk):
                    id_to_action[hid] = action
                    hid += 1
                else:
                    failed.append(combo)

            ready_evt.set()

            while u32.GetMessageW(ctypes.byref(msg), None, 0, 0) > 0:
                if msg.message == WM_HOTKEY:
                    act = id_to_action.get(int(msg.wParam))
                    if act:
                        try:
                            self._on_trigger(act)
                        except Exception:
                            pass

            for reg_id in id_to_action:
                try:
                    u32.UnregisterHotKey(None, reg_id)
                except Exception:
                    pass
            self._thread_id = 0

        self._thread = threading.Thread(target=loop, daemon=True)
        self._thread.start()
        ready_evt.wait(timeout=1.5)
        return failed

    def stop(self) -> None:
        tid = self._thread_id
        if tid:
            try:
                ctypes.windll.user32.PostThreadMessageW(tid, WM_QUIT, 0, 0)
            except Exception:
                pass
        if self._thread and self._thread.is_alive():
            self._thread.join(timeout=1.0)
        self._thread = None
        self._thread_id = 0


# ==================== WINDOWS STARTUP HELPER ====================

STARTUP_REG_PATH = r"Software\Microsoft\Windows\CurrentVersion\Run"
STARTUP_REG_NAME = "SongzaALTS"


def get_autostart_enabled() -> bool:
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_READ) as k:
            val, _ = winreg.QueryValueEx(k, STARTUP_REG_NAME)
            return bool(val)
    except Exception:
        return False


def set_autostart_enabled(enabled: bool) -> None:
    import winreg
    with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_SET_VALUE) as k:
        if enabled:
            pyw = sys.executable
            if pyw.lower().endswith("python.exe"):
                cand = pyw[:-10] + "pythonw.exe"
                if os.path.exists(cand):
                    pyw = cand
            script = os.path.abspath(__file__)
            cmd = f'"{pyw}" "{script}"'
            winreg.SetValueEx(k, STARTUP_REG_NAME, 0, winreg.REG_SZ, cmd)
        else:
            try:
                winreg.DeleteValue(k, STARTUP_REG_NAME)
            except FileNotFoundError:
                pass


# ==================== MCP CLIENT ====================

class _McpToolError(Exception):
    """Logical MCP tool error (connection is still healthy — do NOT restart RoALT --mcp)."""


class RoAltMcpClient:
    """Thread-safe persistent stdio MCP client for RoALT.exe --mcp."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._proc: Optional[subprocess.Popen] = None
        self._req_id = 0

    def _ensure_roalt_gui_ready(self) -> None:
        """Prevent RoALT --mcp from spawning RoALT in buggy --tray mode on Windows startup."""
        try:
            if not os.path.exists(ROALT_EXE):
                return
            # Check if a main RoALT.exe (non --mcp) is already running (avoid deprecated wmic on Win11)
            if ctypes.windll.user32.FindWindowW(None, "RoALT"):
                return
            out = subprocess.check_output(
                [
                    "powershell", "-NoProfile", "-Command",
                    "Get-CimInstance Win32_Process -Filter \"name='RoALT.exe'\" | Where-Object { $_.CommandLine -notlike '*--mcp*' } | Select-Object -ExpandProperty ProcessId",
                ],
                text=True, stderr=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW,
            )
            if any(line.strip().isdigit() for line in out.splitlines()):
                return

            # On fresh Windows boot, wait briefly for Shell/WebView2 to settle
            try:
                uptime_ms = ctypes.windll.kernel32.GetTickCount64()
                if uptime_ms < 45000:
                    time.sleep(min(10.0, (45000 - uptime_ms) / 1000.0))
            except Exception:
                pass

            wd_path = os.path.join(os.environ.get("LOCALAPPDATA", ""), "RoALT", "watchdog.json")
            try:
                if wd_path and os.path.exists(wd_path):
                    os.remove(wd_path)
            except Exception:
                pass

            # Launch RoALT GUI normally (no --tray) and wait for its main window before connecting --mcp
            subprocess.Popen([ROALT_EXE], cwd=os.path.dirname(ROALT_EXE))
            u32 = ctypes.windll.user32
            deadline = time.monotonic() + 7.0
            while time.monotonic() < deadline:
                time.sleep(0.5)
                if u32.FindWindowW(None, "RoALT"):
                    time.sleep(0.8)
                    break
        except Exception:
            pass

    def _ensure_connected(self) -> None:
        if self._proc is not None and self._proc.poll() is None:
            return
        self._close_locked()
        self._ensure_roalt_gui_ready()
        self._proc = subprocess.Popen(
            [ROALT_EXE, "--mcp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            creationflags=CREATE_NO_WINDOW,
        )
        init_id = self._next_id()
        self._send_locked({
            "jsonrpc": "2.0",
            "id": init_id,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": {"name": "SongzaALTS", "version": "6.0.0"},
            },
        })
        self._read_response_locked(init_id)
        self._send_locked({"jsonrpc": "2.0", "method": "notifications/initialized"})

    def _next_id(self) -> int:
        self._req_id += 1
        return self._req_id

    def _send_locked(self, payload: dict) -> None:
        assert self._proc and self._proc.stdin
        self._proc.stdin.write(json.dumps(payload) + "\n")
        self._proc.stdin.flush()

    def _read_response_locked(self, expected_id: int) -> dict:
        assert self._proc and self._proc.stdout
        for _ in range(50):
            line = self._proc.stdout.readline()
            if not line:
                raise RuntimeError("RoALT MCP connection closed")
            msg = json.loads(line)
            if msg.get("id") == expected_id:
                return msg
        raise RuntimeError("MCP response timeout")

    def _close_locked(self) -> None:
        if self._proc is not None:
            try:
                self._proc.terminate()
            except Exception:
                pass
            self._proc = None

    def call_tool(self, name: str, arguments: Optional[dict] = None) -> Any:
        with self._lock:
            for attempt in range(2):
                try:
                    self._ensure_connected()
                    req_id = self._next_id()
                    self._send_locked({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "method": "tools/call",
                        "params": {"name": name, "arguments": arguments or {}},
                    })
                    resp = self._read_response_locked(req_id)
                    if "error" in resp:
                        raise RuntimeError(resp["error"].get("message", "MCP error"))
                    result = resp.get("result", {})
                    if result.get("isError"):
                        texts = [c.get("text", "") for c in result.get("content", []) if c.get("type") == "text"]
                        raise _McpToolError(" ".join(texts) or "Tool error")
                    texts = [c.get("text", "") for c in result.get("content", []) if c.get("type") == "text"]
                    raw = "\n".join(texts).strip()
                    try:
                        return json.loads(raw)
                    except Exception:
                        return raw
                except _McpToolError as exc:
                    raise RuntimeError(str(exc)) from None
                except Exception as exc:
                    if "Take control" in str(exc) or "Not found" in str(exc) or "locked" in str(exc) or "already running" in str(exc):
                        raise
                    self._close_locked()
                    if attempt == 1:
                        raise

    def close(self) -> None:
        with self._lock:
            self._close_locked()


# ==================== GLASS UI COMPONENTS ====================

class SlimScrollbar(tk.Canvas):
    """Sleek 7px dark rounded pill scrollbar for Tkinter Canvas / Text widgets."""

    def __init__(self, parent: tk.Widget, command: Callable, bg_color: str = "#0F1219", width: int = 7) -> None:
        super().__init__(parent, width=width, height=1, bg=bg_color, highlightthickness=0, bd=0, cursor="hand2")
        self._command = command
        self._first = 0.0
        self._last = 1.0
        self._hover = False
        self._dragging = False
        self._drag_offset = 0.0
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: (setattr(self, "_hover", True), self._draw()))
        self.bind("<Leave>", lambda _e: (setattr(self, "_hover", False), self._draw()))
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<B1-Motion>", self._on_drag)
        self.bind("<ButtonRelease-1>", lambda _e: (setattr(self, "_dragging", False), self._draw()))

    def set(self, first: Any, last: Any) -> None:
        try:
            self._first = max(0.0, min(1.0, float(first)))
            self._last = max(0.0, min(1.0, float(last)))
        except Exception:
            self._first, self._last = 0.0, 1.0
        self._draw()

    def _on_press(self, e) -> None:
        if self._last - self._first >= 0.999:
            return
        h = max(1, self.winfo_height())
        y1 = self._first * h
        y2 = max(y1 + 18, self._last * h)
        if y1 <= e.y <= y2:
            self._dragging = True
            self._drag_offset = e.y - y1
        else:
            frac = max(0.0, min(1.0, (e.y - (y2 - y1) / 2) / h))
            self._command("moveto", frac)
        self._draw()

    def _on_drag(self, e) -> None:
        if not self._dragging:
            return
        h = max(1, self.winfo_height())
        frac = max(0.0, min(1.0, (e.y - self._drag_offset) / h))
        self._command("moveto", frac)

    def _draw(self) -> None:
        self.delete("all")
        if self._last - self._first >= 0.999:
            return
        w = max(5, self.winfo_width() if self.winfo_width() > 1 else 7)
        h = max(24, self.winfo_height() if self.winfo_height() > 1 else 80)
        draw_rounded_rect(self, 1, 2, w - 1, h - 2, 3, fill="#161B26", outline="")
        y1 = 2 + self._first * (h - 4)
        y2 = max(y1 + 20, 2 + self._last * (h - 4))
        y2 = min(h - 2, y2)
        col = "#38BDF8" if (self._hover or self._dragging) else "#38435C"
        draw_rounded_rect(self, 1, y1, w - 1, y2, 3, fill=col, outline="")


def bind_mousewheel_tree(widget: tk.Widget, handler: Callable, skip: Optional[set[tk.Widget]] = None) -> None:
    """Recursively bind <MouseWheel> across a widget subtree so hovering child labels/buttons/checkboxes never blocks scrolling."""
    if skip and widget in skip:
        return
    widget.bind("<MouseWheel>", handler, add="+")
    for ch in widget.winfo_children():
        bind_mousewheel_tree(ch, handler, skip=skip)


def natural_sort_key(text: str) -> list[Any]:
    return [int(tok) if tok.isdigit() else tok.lower() for tok in re.split(r"(\d+)", str(text or ""))]


class GlassToggle(tk.Canvas):
    def __init__(
        self, parent: tk.Widget, initial: bool = True,
        on_toggle: Optional[Callable[[], None]] = None,
        bg_color: str = "#1C202B", on_color: str = "#30D158", off_color: str = "#393E4F",
    ) -> None:
        super().__init__(parent, width=44, height=24, bg=bg_color, highlightthickness=0, cursor="hand2")
        self._pos = 1.0 if initial else 0.0
        self._target = self._pos
        self._on_color = on_color
        self._off_color = off_color
        self._on_toggle = on_toggle
        self._animating = False
        self.bind("<Button-1>", lambda _e: self._on_toggle() if self._on_toggle else None)
        self._draw()

    def set_state(self, state: bool) -> None:
        self._target = 1.0 if state else 0.0
        if not self._animating:
            self._animating = True
            self._animate()

    def _animate(self) -> None:
        diff = self._target - self._pos
        if abs(diff) < 0.025:
            self._pos = self._target
            self._draw()
            self._animating = False
            return
        self._pos += diff * 0.30
        self._draw()
        self.after(16, self._animate)

    def _draw(self) -> None:
        self.delete("all")
        fill = lerp_color(self._off_color, self._on_color, self._pos)
        border = lerp_color("#3D4659", self._on_color, 0.45 * self._pos)
        draw_rounded_rect(self, 2, 2, 42, 22, 10, fill=fill, outline=border, width=1)
        kx = 4 + self._pos * 18
        self.create_oval(kx, 5, kx + 16, 21, fill="#0D1017", outline="")
        self.create_oval(kx, 4, kx + 16, 20, fill="#F8FAFC", outline="")


class GlassMiniButton(tk.Canvas):
    def __init__(
        self, parent: tk.Widget, text: str, command: Callable[[], None],
        parent_bg: str = "#1C202B", fill_idle: str = "#0A84FF", fill_hover: str = "#389CFF",
        border_idle: str = "#3B9EFF", text_color: str = "#FFFFFF",
        width: int = 44, height: int = 24, radius: int = 8, font_size: int = 8,
        repeat: bool = False,
    ) -> None:
        super().__init__(parent, width=width, height=height, bg=parent_bg, highlightthickness=0, cursor="hand2")
        self._text = text
        self._cmd = command
        self._fill_idle = fill_idle
        self._fill_hover = fill_hover
        self._border_idle = border_idle
        self._text_color = text_color
        self._radius = radius
        self._font_size = font_size
        self._repeat = repeat
        self._repeat_id: Optional[str] = None
        self._hover = False
        self._pressed = False
        self._t = 0.0
        self._target = 0.0
        self._anim = False
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: (setattr(self, "_hover", True), self._set_target(1.0)))
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)
        self._draw()

    def set_text(
        self,
        text: str,
        fill_idle: Optional[str] = None,
        fill_hover: Optional[str] = None,
        border_idle: Optional[str] = None,
        text_color: Optional[str] = None,
    ) -> None:
        self._text = text
        if fill_idle:
            self._fill_idle = fill_idle
        if fill_hover:
            self._fill_hover = fill_hover
        if border_idle:
            self._border_idle = border_idle
        if text_color:
            self._text_color = text_color
        self._draw()

    def _set_target(self, val: float) -> None:
        self._target = val
        if not self._anim:
            self._anim = True
            self._step()

    def _step(self) -> None:
        diff = self._target - self._t
        if abs(diff) < 0.06:
            self._t = self._target
            self._draw()
            self._anim = False
            return
        self._t += diff * 0.38
        self._draw()
        self.after(16, self._step)

    def _cancel_repeat(self) -> None:
        if self._repeat_id is not None:
            try:
                self.after_cancel(self._repeat_id)
            except Exception:
                pass
            self._repeat_id = None

    def _on_leave(self, _e) -> None:
        self._hover = False
        if self._repeat:
            self._pressed = False
            self._cancel_repeat()
        self._set_target(0.0)

    def _on_press(self, _e) -> None:
        self._pressed = True
        self._draw()
        if self._repeat:
            self._cmd()
            self._cancel_repeat()
            self._repeat_id = self.after(340, self._repeat_tick)

    def _repeat_tick(self) -> None:
        self._repeat_id = None
        if self._pressed:
            self._cmd()
            self._repeat_id = self.after(95, self._repeat_tick)

    def _on_release(self, e) -> None:
        was_pressed = self._pressed
        self._pressed = False
        self._cancel_repeat()
        self._draw()
        if was_pressed and not self._repeat:
            w = max(22, self.winfo_width() if self.winfo_width() > 1 else int(self["width"]))
            h = max(18, self.winfo_height() if self.winfo_height() > 1 else int(self["height"]))
            if -6 <= e.x <= w + 6 and -6 <= e.y <= h + 6:
                self._cmd()

    def _draw(self) -> None:
        self.delete("all")
        w = max(22, self.winfo_width() if self.winfo_width() > 1 else int(self["width"]))
        h = max(18, self.winfo_height() if self.winfo_height() > 1 else int(self["height"]))
        pad = 2 if self._pressed else 1
        t = 1.0 if self._pressed else self._t
        fill = lerp_color(self._fill_idle, self._fill_hover, t)
        bd = lerp_color(self._border_idle, "#7DD3FC", 0.35 * t)
        draw_rounded_rect(self, pad, pad, w - pad, h - pad, self._radius, fill=fill, outline=bd, width=1)
        self.create_text(w / 2, h / 2, text=self._text, fill=self._text_color, font=("Segoe UI Semibold", self._font_size), anchor="center")


class GlassStatPill(tk.Canvas):
    def __init__(self, parent: tk.Widget, label: str, initial: str, val_color: str, parent_bg: str = "#13151C") -> None:
        super().__init__(parent, height=44, bg=parent_bg, highlightthickness=0)
        self._label = label
        self._val = initial
        self._val_color = val_color
        self.bind("<Configure>", lambda _e: self._draw())
        self._draw()

    def set_value(self, val: str, color: Optional[str] = None) -> None:
        self._val = val
        if color:
            self._val_color = color
        self._draw()

    def _draw(self) -> None:
        self.delete("all")
        w = max(60, self.winfo_width() if self.winfo_width() > 1 else 84)
        h = max(38, self.winfo_height() if self.winfo_height() > 1 else 44)
        draw_rounded_rect(self, 1, 1, w - 1, h - 1, 11, fill="#171C26", outline="#283142", width=1)
        self.create_line(10, 2, w - 10, 2, fill="#334059", width=1)
        self.create_text(10, 13, text=self._label, fill="#94A3B8", font=("Segoe UI Semibold", 7), anchor="w")
        self.create_text(10, 29, text=self._val, fill=self._val_color, font=("Segoe UI Bold", 10), anchor="w")


class GlassSegmentedControl(tk.Canvas):
    def __init__(self, parent: tk.Widget, tabs: list[str], on_select: Callable[[int], None], parent_bg: str = "#13151C") -> None:
        super().__init__(parent, height=32, bg=parent_bg, highlightthickness=0, cursor="hand2")
        self._tabs = tabs
        self._on_select = on_select
        self._index = 0
        self._pos = 0.0
        self._anim = False
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Button-1>", self._on_click)
        self._draw()

    def set_index(self, idx: int, trigger: bool = True) -> None:
        idx = max(0, min(len(self._tabs) - 1, int(idx)))
        if idx != self._index:
            self._index = idx
            if trigger:
                self._on_select(idx)
            if not self._anim:
                self._anim = True
                self._animate()

    def _on_click(self, event) -> None:
        w = max(1, self.winfo_width())
        idx = min(len(self._tabs) - 1, max(0, int(event.x / (w / len(self._tabs)))))
        self.set_index(idx, trigger=True)

    def _animate(self) -> None:
        diff = self._index - self._pos
        if abs(diff) < 0.04:
            self._pos = float(self._index)
            self._draw()
            self._anim = False
            return
        self._pos += diff * 0.45
        self._draw()
        self.after(12, self._animate)

    def _draw(self) -> None:
        self.delete("all")
        w = max(120, self.winfo_width() if self.winfo_width() > 1 else 260)
        h = max(28, self.winfo_height() if self.winfo_height() > 1 else 32)
        n = len(self._tabs)
        seg_w = (w - 6) / n
        draw_rounded_rect(self, 1, 1, w - 1, h - 1, 10, fill="#131722", outline="#252E40", width=1)
        px1 = 3 + self._pos * seg_w
        px2 = px1 + seg_w
        draw_rounded_rect(self, px1, 3, px2, h - 3, 8, fill="#1F2B42", outline="#38BDF8", width=1)
        for i, title in enumerate(self._tabs):
            cx = 3 + (i + 0.5) * seg_w
            fg = "#FFFFFF" if i == self._index else "#94A3B8"
            self.create_text(cx, h / 2, text=title, fill=fg, font=("Segoe UI Semibold", 8), anchor="center")


class GlassTileButton(tk.Canvas):
    def __init__(
        self, parent: tk.Widget, icon: str, title: str, subtitle: str, command: Callable[[], None],
        parent_bg: str = "#13151C", accent: str = "#F5F7FF", badge_tint: str = "#0A84FF",
        width: int = 120, height: int = 54,
    ) -> None:
        super().__init__(parent, width=width, height=height, bg=parent_bg, highlightthickness=0, cursor="hand2")
        self._icon = icon
        self._title = title
        self._sub = subtitle
        self._cmd = command
        self._accent = accent
        self._badge_tint = badge_tint
        self._t = 0.0
        self._target = 0.0
        self._pressed = False
        self._anim = False
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: self._set_target(1.0))
        self.bind("<Leave>", lambda _e: (setattr(self, "_pressed", False), self._set_target(0.0)))
        self.bind("<ButtonPress-1>", lambda _e: (setattr(self, "_pressed", True), self._draw()))
        self.bind("<ButtonRelease-1>", self._on_release)
        self._draw()

    def _on_release(self, _e) -> None:
        ok = self._pressed
        self._pressed = False
        self._draw()
        if ok:
            self._cmd()

    def _set_target(self, val: float) -> None:
        self._target = val
        if not self._anim:
            self._anim = True
            self._step()

    def _step(self) -> None:
        diff = self._target - self._t
        if abs(diff) < 0.04:
            self._t = self._target
            self._draw()
            self._anim = False
            return
        self._t += diff * 0.34
        self._draw()
        self.after(16, self._step)

    def _draw(self) -> None:
        self.delete("all")
        w = max(48, self.winfo_width() if self.winfo_width() > 1 else int(self["width"]))
        h = max(36, self.winfo_height() if self.winfo_height() > 1 else int(self["height"]))
        pad = 2 if self._pressed else 1
        fill = "#28334A" if self._pressed else lerp_color("#171C26", "#202838", self._t)
        border = lerp_color("#283142", "#4B6085", self._t)
        draw_rounded_rect(self, pad, pad, w - pad, h - pad, 12, fill=fill, outline=border, width=1)
        cy = h / 2
        badge_bg = lerp_color("#202737", self._badge_tint, 0.25 + 0.35 * self._t)
        self.create_oval(10, cy - 12, 34, cy + 12, fill=badge_bg, outline="")
        self.create_text(22, cy, text=self._icon, fill=self._accent, font=("Segoe UI Symbol", 11))
        self.create_text(41, cy - 8, text=self._title, fill="#F8FAFC", font=("Segoe UI Semibold", 9), anchor="w")
        self.create_text(41, cy + 8, text=self._sub, fill="#94A3B8", font=("Segoe UI", 8), anchor="w")


class GlassPillAction(tk.Canvas):
    def __init__(
        self, parent: tk.Widget, icon: str, title: str, right_tag: str, command: Callable[[], None],
        parent_bg: str = "#13151C", fill_idle: str = "#1E2331", fill_hover: str = "#2A3145",
        border_idle: str = "#333B50", border_hover: str = "#64D2FF", accent: str = "#64D2FF", height: int = 36,
    ) -> None:
        super().__init__(parent, height=height, bg=parent_bg, highlightthickness=0, cursor="hand2")
        self._icon = icon
        self._title = title
        self._tag = right_tag
        self._cmd = command
        self._fill_idle = fill_idle
        self._fill_hover = fill_hover
        self._border_idle = border_idle
        self._border_hover = border_hover
        self._accent = accent
        self._t = 0.0
        self._target = 0.0
        self._pressed = False
        self._anim = False
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: self._set_target(1.0))
        self.bind("<Leave>", lambda _e: (setattr(self, "_pressed", False), self._set_target(0.0)))
        self.bind("<ButtonPress-1>", lambda _e: (setattr(self, "_pressed", True), self._draw()))
        self.bind("<ButtonRelease-1>", self._on_release)
        self._draw()

    def _on_release(self, _e) -> None:
        ok = self._pressed
        self._pressed = False
        self._draw()
        if ok:
            self._cmd()

    def _set_target(self, val: float) -> None:
        self._target = val
        if not self._anim:
            self._anim = True
            self._step()

    def _step(self) -> None:
        diff = self._target - self._t
        if abs(diff) < 0.05:
            self._t = self._target
            self._draw()
            self._anim = False
            return
        self._t += diff * 0.35
        self._draw()
        self.after(16, self._step)

    def _draw(self) -> None:
        self.delete("all")
        w = max(55, self.winfo_width() if self.winfo_width() > 1 else 100)
        h = max(28, self.winfo_height() if self.winfo_height() > 1 else int(self["height"]))
        pad = 2 if self._pressed else 1
        fill = lerp_color(self._fill_idle, self._fill_hover, 1.0 if self._pressed else self._t)
        border = lerp_color(self._border_idle, self._border_hover, self._t)
        draw_rounded_rect(self, pad, pad, w - pad, h - pad, 13, fill=fill, outline=border, width=1)
        self.create_line(12, pad + 1, w - 12, pad + 1, fill=lerp_color("#434D66", "#7E94C4", self._t), width=1)
        if self._tag:
            self.create_text(18, h / 2, text=self._icon, fill=self._accent, font=("Segoe UI Symbol", 11))
            self.create_text(33, h / 2, text=self._title, fill="#FFFFFF", font=("Segoe UI Semibold", 9), anchor="w")
            self.create_text(w - 13, h / 2, text=self._tag, fill="#A5B0CA", font=("Segoe UI", 8), anchor="e")
        else:
            self.create_text(w / 2, h / 2, text=f"{self._icon}  {self._title}", fill="#F5F7FF", font=("Segoe UI Semibold", 9), anchor="center")


class GlassHoldButton(tk.Canvas):
    def __init__(
        self, parent: tk.Widget, text: str, command: Callable[[], None],
        hold_ms: int = 1100, parent_bg: str = "#1C202B",
        width: int = 64, height: int = 24, radius: int = 8, font_size: int = 8,
        on_hold_change: Optional[Callable[[bool], None]] = None,
    ) -> None:
        super().__init__(parent, width=width, height=height, bg=parent_bg, highlightthickness=0, cursor="hand2")
        self._text = text
        self._cmd = command
        self._hold_ms = max(300, hold_ms)
        self._radius = radius
        self._font_size = font_size
        self._on_hold_change = on_hold_change
        self._hover = False
        self._holding = False
        self._fired = False
        self._start_t = 0.0
        self._progress = 0.0
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: (setattr(self, "_hover", True), self._draw()))
        self.bind("<Leave>", self._on_cancel)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)
        self._draw()

    def _set_hold_flag(self, val: bool) -> None:
        if self._on_hold_change:
            try:
                self._on_hold_change(val)
            except Exception:
                pass

    def _on_press(self, _e) -> None:
        self._holding = True
        self._fired = False
        self._set_hold_flag(True)
        self._start_t = time.monotonic()
        self._progress = 0.0
        self._tick()

    def _on_release(self, _e) -> None:
        self._holding = False
        self._set_hold_flag(False)
        if not self._fired:
            self._progress = 0.0
            self._draw()

    def _on_cancel(self, _e) -> None:
        self._hover = False
        if self._holding:
            self._holding = False
            self._set_hold_flag(False)
        self._progress = 0.0
        self._draw()

    def _tick(self) -> None:
        if not self._holding:
            return
        elapsed = (time.monotonic() - self._start_t) * 1000.0
        self._progress = min(1.0, elapsed / self._hold_ms)
        self._draw()
        if self._progress >= 1.0:
            self._holding = False
            self._fired = True
            self._set_hold_flag(False)
            self._cmd()
            self.after(220, self._reset_after_fire)
            return
        self.after(16, self._tick)

    def _reset_after_fire(self) -> None:
        self._progress = 0.0
        self._fired = False
        self._draw()

    def _draw(self) -> None:
        self.delete("all")
        w = max(44, self.winfo_width() if self.winfo_width() > 1 else int(self["width"]))
        h = max(20, self.winfo_height() if self.winfo_height() > 1 else int(self["height"]))
        bg = "#38232C" if (self._hover or self._holding) else "#2A1E24"
        bd = "#FF453A" if (self._hover or self._holding) else "#5A333C"
        draw_rounded_rect(self, 1, 1, w - 1, h - 1, self._radius, fill=bg, outline=bd, width=1)
        if self._progress > 0.01:
            pw = max(6, (w - 4) * self._progress)
            draw_rounded_rect(self, 2, 2, 2 + pw, h - 2, max(4, self._radius - 2), fill="#D9383A", outline="")
        lbl = "Stopped!" if self._fired else (f"{int(self._progress * 100)}%" if self._holding else self._text)
        fg = "#FFFFFF" if (self._holding or self._fired) else "#FFB4B8"
        self.create_text(w / 2, h / 2, text=lbl, fill=fg, font=("Segoe UI Semibold", self._font_size), anchor="center")


class GlassTooltip:
    """Sleek dark frosted glass hover tooltip near the cursor."""

    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self._win: Optional[tk.Toplevel] = None
        self._after_id: Optional[str] = None

    def attach(self, widget: tk.Widget, text: str) -> None:
        widget.bind("<Enter>", lambda e, t=text: self._schedule(t, e), add="+")
        widget.bind("<Leave>", lambda _e: self.hide(), add="+")
        widget.bind("<ButtonPress-1>", lambda _e: self.hide(), add="+")

    def _schedule(self, text: str, event) -> None:
        self.hide()
        x = event.x_root + 12
        y = event.y_root + 16
        self._after_id = self.root.after(280, lambda: self._show(text, x, y))

    def _show(self, text: str, x: int, y: int) -> None:
        self._after_id = None
        try:
            tw = tk.Toplevel(self.root)
            tw.overrideredirect(True)
            tw.transient(self.root)
            tw.attributes("-topmost", True)
            tw.attributes("-alpha", 0.98)
            tw.configure(bg="#475569")
            box = tk.Frame(tw, bg="#111622", padx=10, pady=6)
            box.pack(fill="both", expand=True, padx=1, pady=1)
            tk.Label(box, text=text, fg="#F8FAFC", bg="#111622", font=("Segoe UI", 8), justify="left", wraplength=240).pack()
            tw.update_idletasks()
            w, h = tw.winfo_reqwidth(), tw.winfo_reqheight()
            sw, sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
            px = max(8, min(x, sw - w - 10))
            py = y if (y + h + 10 <= sh) else max(8, y - h - 22)
            tw.geometry(f"{w}x{h}+{px}+{py}")
            tw.lift()
            try:
                tw_hwnd = ctypes.windll.user32.GetParent(tw.winfo_id()) or tw.winfo_id()
                ctypes.windll.user32.SetWindowPos(tw_hwnd, -1, px, py, w, h, 0x0010 | 0x0040)
            except Exception:
                pass
            self._win = tw
        except Exception:
            pass

    def hide(self) -> None:
        if self._after_id is not None:
            try:
                self.root.after_cancel(self._after_id)
            except Exception:
                pass
            self._after_id = None
        if self._win is not None:
            try:
                self._win.destroy()
            except Exception:
                pass
            self._win = None


class HotkeyRecorderBox(tk.Entry):
    """Click to record any key combo (e.g. Ctrl+Alt+S, F8) or press Backspace/Esc to clear."""

    def __init__(
        self, parent: tk.Widget, initial: str, on_change: Callable[[str], None],
        on_focus_in: Optional[Callable[[], None]] = None,
        on_focus_out: Optional[Callable[[], None]] = None, **kw,
    ) -> None:
        self._var = tk.StringVar(value=initial)
        self._on_change = on_change
        self._on_focus_in = on_focus_in
        self._on_focus_out = on_focus_out
        self._recording = False
        super().__init__(
            parent, textvariable=self._var, width=13, bg="#131620", fg="#64D2FF",
            insertbackground="#64D2FF", relief="flat", highlightthickness=1,
            highlightbackground="#353D52", highlightcolor="#64D2FF",
            font=("Segoe UI Semibold", 8), justify="center", cursor="hand2", **kw,
        )
        self.bind("<FocusIn>", self._start_rec)
        self.bind("<FocusOut>", self._stop_rec)
        self.bind("<KeyPress>", self._on_key)

    def get_combo(self) -> str:
        val = self._var.get().strip()
        return "Off" if val in ("", "Press keys…") else val

    def _start_rec(self, _e) -> None:
        self._recording = True
        self._prev = self._var.get()
        self._var.set("Press keys…")
        self.configure(fg="#FFD60A")
        if self._on_focus_in:
            self._on_focus_in()

    def _stop_rec(self, _e) -> None:
        self._recording = False
        if self._var.get() == "Press keys…":
            self._var.set(self._prev)
        self.configure(fg="#64D2FF")
        if self._on_focus_out:
            self._on_focus_out()

    def _on_key(self, event) -> str:
        ks = event.keysym
        if ks in ("Control_L", "Control_R", "Alt_L", "Alt_R", "Shift_L", "Shift_R", "Win_L", "Win_R", "Super_L", "Super_R"):
            return "break"
        if ks in ("BackSpace", "Delete", "Escape"):
            self._var.set("Off")
            self._prev = "Off"
            self.configure(fg="#8E97AF")
            self._on_change("Off")
            return "break"

        # Use Win32 GetAsyncKeyState so NumLock (0x0008) never fakes Alt!
        u32 = ctypes.windll.user32
        mods = []
        if u32.GetAsyncKeyState(0x11) & 0x8000:  # VK_CONTROL
            mods.append("Ctrl")
        if u32.GetAsyncKeyState(0x12) & 0x8000:  # VK_MENU (Alt)
            mods.append("Alt")
        if u32.GetAsyncKeyState(0x10) & 0x8000:  # VK_SHIFT
            mods.append("Shift")

        # When Ctrl/Alt is held, event.keycode gives exact Win32 VK (A-Z, 0-9, F1-F12)
        kc = int(getattr(event, "keycode", 0) or 0)
        if 65 <= kc <= 90:
            key_name = chr(kc)
        elif 48 <= kc <= 57:
            key_name = chr(kc)
        elif 112 <= kc <= 123:
            key_name = f"F{kc - 111}"
        else:
            key_name = ks.upper()
            if key_name == "PRIOR":
                key_name = "PGUP"
            elif key_name == "NEXT":
                key_name = "PGDN"
            elif key_name == "RETURN":
                key_name = "ENTER"

        combo = "+".join(mods + [key_name]) if mods else key_name
        if parse_hotkey(combo) is None:
            return "break"
        self._var.set(combo)
        self._prev = combo
        self.configure(fg="#30D158")
        self._on_change(combo)
        return "break"


# ==================== MAIN APPLICATION ====================

class SongzaAltsApp:
    OUTER_BORDER = "#3A465E"
    BG = "#0F1219"
    GLASS = "#171C26"
    GLASS_BORDER = "#273042"
    TEXT = "#F8FAFC"
    MUTED = "#94A3B8"
    IOS_BLUE = "#2563EB"
    IOS_SKY = "#38BDF8"
    IOS_GREEN = "#22C55E"
    IOS_AMBER = "#F59E0B"
    IOS_ROSE = "#EF4444"

    MIN_W = 312
    MAX_W = 480
    DEFAULT_W = 338

    def __init__(self) -> None:
        self.mcp = RoAltMcpClient()
        self._prefs = self._load_settings()

        self.anti_afk_enabled = bool(self._prefs.get("anti_afk", True))
        self.human_afk_enabled = bool(self._prefs.get("human_afk", True))
        self.headless_enabled = bool(self._prefs.get("headless_enabled", False))
        self.headless_scan_interval = clamp_headless_interval(int(self._prefs.get("headless_scan_interval", 10)))
        hm = str(self._prefs.get("headless_mode", "ultra")).lower()
        self.headless_mode: str = hm if hm in ("ultra", "fast", "turbo") else "ultra"
        self.collapsed = False
        self.ghost_mode = bool(self._prefs.get("ghost_mode", False))
        self.badges_enabled = bool(self._prefs.get("badges_enabled", True))
        self.auto_heal_enabled = bool(self._prefs.get("auto_heal", True))
        self.autostart_enabled = get_autostart_enabled()
        self.custom_fps = clamp_roalt_fps(int(self._prefs.get("custom_fps", self._read_current_fps())))
        raw_cpu = self._prefs.get("custom_cpu_cap", 6)
        self.custom_cpu_cap: Optional[int] = None if raw_cpu is None else int(raw_cpu)
        self.queue_delay_val = int(self._prefs.get("queue_delay_val", 30))
        self.queue_delay_unit = str(self._prefs.get("queue_delay_unit", "sec"))
        if self.queue_delay_unit not in ("sec", "min"):
            self.queue_delay_unit = "sec"
        saved_hk = self._prefs.get("hotkeys", {})
        self.hotkeys: dict[str, str] = {k: str(saved_hk.get(k, v)) for k, v in DEFAULT_HOTKEYS.items()}

        self._user_width = max(self.MIN_W, min(self.MAX_W, int(self._prefs.get("width", self.DEFAULT_W))))
        self._target_alpha = 0.56 if self.ghost_mode else 0.89

        self._badge_windows: dict[int, tuple[tk.Toplevel, tk.Label, tk.Label, str, int]] = {}
        self._last_tile_layout: dict[int, tuple[int, int, int, int]] = {}
        self._micro_grid_active: bool = False
        self._headless_limiter = _HeadlessCpuLimiter()
        self._headless_hwnds: set[int] = set()
        self._headless_cloaked: set[int] = set()
        self._headless_saved_exstyle: dict[int, int] = {}
        self._headless_manual_shown: set[int] = set()
        self._headless_saved_rects: dict[int, tuple[int, int, int, int]] = {}
        self._headless_last_wake_ts: dict[int, float] = {}
        self._headless_last_trim_ts: dict[int, float] = {}
        self._headless_first_seen_ts: dict[int, float] = {}
        self._headless_pulse_lock = threading.Lock()
        self._pulsing_hwnd: Optional[int] = None
        self._headless_scan_stop_evt = threading.Event()
        self._headless_wake_evt = threading.Event()
        self._headless_last_list_sig: tuple = ()
        self._headless_interval_debounce_id: Optional[str] = None
        self._headless_list_frame: Optional[tk.Frame] = None
        self._headless_list_canvas: Optional[tk.Canvas] = None
        self._headless_wheel_fn: Optional[Callable] = None
        self.active_tab = 0  # 0=Controls, 1=Teams, 2=Tuning, 3=Logs
        self.instances: list[dict] = []
        self.accounts: list[dict] = []
        self.favourites: list[dict] = []
        self._last_fav_sig: tuple = ()
        self._last_team_counts_sig: tuple = ()
        self._last_accts_sig: tuple = ()
        self._last_bp_sync_sig: tuple = ()
        self._pending_learn_prev_bp: tuple = ()
        self._prev_inst_states: dict[str, tuple[str, str]] = {}
        self._starting_since: dict[str, float] = {}
        self._ingame_since: dict[str, float] = {}
        self._last_activity_id: int = 0
        self._activity_seeded: bool = False
        self._last_auto_heal_ts: float = 0.0
        self._fps_debounce_id: Optional[str] = None
        self._cpu_debounce_id: Optional[str] = None
        self._keepalive_stop_evt = threading.Event()
        self._keepalive_interval_s = 480  # 8 minutes -> 2 waves inside every 20-min Roblox idle window
        self._next_keepalive_ts: float = time.monotonic() + 90.0
        self._last_pulse_count: int = 0
        self._afk_session_salt: int = random.randint(1, 0x7FFFFFFF)
        self._afk_due_ts: dict[int, float] = {}
        self._afk_pulse_seq: dict[int, int] = {}
        self._user_was_idle: bool = False
        self._last_synth_tick: Optional[int] = None
        self._last_synth_cursor: tuple[int, int] = (0, 0)
        self._log_lines: list[tuple[str, str, str]] = []
        self._console_text: Optional[tk.Text] = None
        self._console_health_lbl: Optional[tk.Label] = None
        self.team_accounts_by_name: dict[str, list[int]] = {}
        self._fav_id_to_name: dict[str, str] = {}
        self.team_accounts: dict[str, list[int]] = self._load_team_map()
        self.selected_queue_fids: set[int] = set()
        self._queue_running = False
        self._queue_cancel_evt = threading.Event()
        self._pending_learn_fav_id: Optional[int] = None
        self._is_holding_btn = False
        self._restarting_for_update = False
        self._busy = False
        self._connected = False
        self._pulse_phase = 0.0
        self._drag_x = 0
        self._drag_y = 0
        self._resize_start_x = 0
        self._resize_start_w = self._user_width

        self.root = tk.Tk()
        self.root.title("SongzaALTS")
        try:
            ico_p = os.path.join(BASE_DIR, "songza_icon.ico")
            if os.path.exists(ico_p):
                self.root.iconbitmap(ico_p)
        except Exception:
            pass
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self.root.overrideredirect(True)
        self.root.attributes("-topmost", True)
        self.root.attributes("-alpha", 0.0)
        self.root.configure(bg=self.OUTER_BORDER)
        self.tip = GlassTooltip(self.root)
        self.hotkey_mgr = GlobalHotkeyManager(self._on_global_hotkey)

        self._build_ui()
        self._restore_window_position()
        self.root.after(40, lambda: apply_win11_glass(self.root))
        self.root.after(20, lambda: self._fade_to(self._target_alpha))
        self.root.after(60, self._animate_pulse)
        self.root.after(250, self._poll_status)
        self.root.after(500, self._apply_hotkeys_silent)
        self.root.after(1000, self._badge_discover_loop)
        self.root.after(1100, self._badge_follow_loop)
        self.root.after(2000, self._start_keepalive_thread)
        self.root.after(1500, self._start_headless_scanner_thread)
        self.root.after(5000, self._update_afk_countdown_ui)
        self.root.after(2500, self._tile_layout_guard_loop)

    # ==================== SETTINGS PERSISTENCE ====================

    def _load_settings(self) -> dict[str, Any]:
        try:
            if os.path.exists(SETTINGS_FILE):
                with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    return data
        except Exception:
            pass
        return {}

    def _save_settings(self) -> None:
        try:
            payload = {
                "x": self.root.winfo_x(),
                "y": self.root.winfo_y(),
                "width": self._user_width,
                "ghost_mode": self.ghost_mode,
                "badges_enabled": self.badges_enabled,
                "anti_afk": self.anti_afk_enabled,
                "human_afk": self.human_afk_enabled,
                "headless_enabled": self.headless_enabled,
                "headless_scan_interval": self.headless_scan_interval,
                "headless_mode": self.headless_mode,
                "auto_heal": self.auto_heal_enabled,
                "custom_fps": self.custom_fps,
                "custom_cpu_cap": self.custom_cpu_cap,
                "queue_delay_val": self.queue_delay_val,
                "queue_delay_unit": self.queue_delay_unit,
                "hotkeys": self.hotkeys,
            }
            with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
        except Exception:
            pass

    def _restore_window_position(self) -> None:
        self.root.update_idletasks()
        sw = self.root.winfo_screenwidth()
        sh = self.root.winfo_screenheight()
        w = self._user_width
        h = self.root.winfo_reqheight()
        if "x" in self._prefs and "y" in self._prefs:
            x = max(6, min(int(self._prefs["x"]), sw - w - 6))
            y = max(6, min(int(self._prefs["y"]), sh - h - 6))
        else:
            x = max(12, sw - w - 18)
            y = 18
        self.root.geometry(f"{w}x{h}+{x}+{y}")

    def _fit_height(self) -> None:
        self.root.update_idletasks()
        w = max(self.MIN_W, self._user_width)
        h = self.root.winfo_reqheight()
        x = self.root.winfo_x()
        y = self.root.winfo_y()
        sw = self.root.winfo_screenwidth()
        sh = self.root.winfo_screenheight()
        x = max(6, min(x, sw - w - 6))
        y = max(6, min(y, sh - h - 6))
        self.root.geometry(f"{w}x{h}+{x}+{y}")

    def _fade_to(self, target: float) -> None:
        cur = float(self.root.attributes("-alpha"))
        diff = target - cur
        if abs(diff) < 0.02:
            self.root.attributes("-alpha", target)
            return
        self.root.attributes("-alpha", cur + diff * 0.25)
        self.root.after(16, lambda: self._fade_to(target))

    # ==================== UI BUILD ====================

    def _build_ui(self) -> None:
        self.shell = tk.Frame(self.root, bg=self.BG, padx=11, pady=9)
        self.shell.pack(fill="both", expand=True, padx=1, pady=1)
        self.root.bind("<Button-1>", self._unfocus_entries_on_bg_click, add="+")

        # --- Header (Draggable) ---
        self.header = tk.Frame(self.shell, bg=self.BG, cursor="fleur")
        self.header.pack(fill="x")

        self.orb = tk.Canvas(self.header, width=14, height=14, bg=self.BG, highlightthickness=0, cursor="fleur")
        self.orb.pack(side="left", padx=(0, 6))

        self.brand_lbl = tk.Label(self.header, text="SongzaALTS", fg=self.TEXT, bg=self.BG, font=("Segoe UI Semibold", 11), cursor="fleur")
        self.brand_lbl.pack(side="left")

        self.mini_pill = tk.Label(self.header, text=" … ", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI Semibold", 8), padx=6, pady=1, cursor="fleur")
        self.mini_pill.pack(side="left", padx=(8, 6))

        self.close_btn = self._hdr_btn(self.header, "×", self._on_close, hover_fg=self.IOS_ROSE)
        self.close_btn.pack(side="right")
        self.tip.attach(self.close_btn, "Close SongzaALTS HUD")

        self.collapse_btn = self._hdr_btn(self.header, "–", self._toggle_collapse, hover_fg=self.IOS_SKY)
        self.collapse_btn.pack(side="right", padx=(0, 2))
        self.tip.attach(self.collapse_btn, "Collapse or expand HUD")

        self.ghost_btn = self._hdr_btn(self.header, "◐", self._toggle_ghost, hover_fg=self.TEXT)
        self.ghost_btn.pack(side="right", padx=(0, 2))
        self.tip.attach(self.ghost_btn, "Toggle see-through glass opacity (56% / 89%)")

        for w in (self.header, self.orb, self.brand_lbl, self.mini_pill):
            w.bind("<ButtonPress-1>", self._start_drag)
            w.bind("<B1-Motion>", self._do_drag)
            w.bind("<ButtonRelease-1>", lambda _e: self._save_settings())

        # --- Collapsible Body ---
        self.body = tk.Frame(self.shell, bg=self.BG)
        self.body.pack(fill="both", expand=True, pady=(9, 0))

        # 1. Rounded Frosted Telemetry Strip
        stats_row = tk.Frame(self.body, bg=self.BG)
        stats_row.pack(fill="x", pady=(0, 8))
        for col in range(3):
            stats_row.columnconfigure(col, weight=1, uniform="stat")

        self.stat_clients = GlassStatPill(stats_row, "IN-GAME", "0/0", self.IOS_GREEN, parent_bg=self.BG)
        self.stat_clients.grid(row=0, column=0, sticky="nsew", padx=(0, 3))

        self.stat_cpu = GlassStatPill(stats_row, "CPU", "0%", self.TEXT, parent_bg=self.BG)
        self.stat_cpu.grid(row=0, column=1, sticky="nsew", padx=2)

        self.stat_ram = GlassStatPill(stats_row, "RAM", "0G", self.IOS_SKY, parent_bg=self.BG)
        self.stat_ram.grid(row=0, column=2, sticky="nsew", padx=(3, 0))

        # 2. iOS Segmented Tab Bar
        self.seg_bar = GlassSegmentedControl(
            self.body, tabs=["Controls", "Teams", "Tuning", "Logs"], on_select=self._switch_tab, parent_bg=self.BG,
        )
        self.seg_bar.pack(fill="x", pady=(0, 8))

        # 3. Tab Pages
        self.pages_host = tk.Frame(self.body, bg=self.BG)
        self.pages_host.pack(fill="both", expand=True)

        self.page_controls = tk.Frame(self.pages_host, bg=self.BG)
        self.page_teams = tk.Frame(self.pages_host, bg=self.BG)
        self.page_tuning = tk.Frame(self.pages_host, bg=self.BG)
        self.page_logs = tk.Frame(self.pages_host, bg=self.BG)
        self._pages = [self.page_controls, self.page_teams, self.page_tuning, self.page_logs]

        self._build_controls_tab(self.page_controls)
        self._build_teams_tab(self.page_teams)
        self._build_tuning_tab(self.page_tuning)
        self._build_logs_tab(self.page_logs)
        self.page_controls.pack(fill="both", expand=True)
        self._log("SongzaALTS ready — Headless, Anti-AFK & Auto-Heal active.", "ok")

        # 4. Bottom Row: Rounded Status Toast + Resize Handle (◢)
        bottom_row = tk.Frame(self.body, bg=self.BG)
        bottom_row.pack(fill="x", pady=(8, 0))
        self.bottom_row = bottom_row

        self.toast_canvas = tk.Canvas(bottom_row, height=26, bg=self.BG, highlightthickness=0)
        self.toast_canvas.pack(side="left", fill="x", expand=True)
        self._toast_msg = "SongzaALTS ready"
        self._toast_col = self.IOS_SKY
        self.toast_canvas.bind("<Configure>", lambda _e: self._draw_toast())
        self._draw_toast()

        self.resize_grip = tk.Canvas(bottom_row, width=18, height=24, bg=self.BG, highlightthickness=0, cursor="size_nw_se")
        self.resize_grip.pack(side="right", padx=(5, 0))
        self._draw_grip("#545E78")
        self.resize_grip.bind("<Enter>", lambda _e: self._draw_grip(self.IOS_SKY))
        self.resize_grip.bind("<Leave>", lambda _e: self._draw_grip("#545E78"))
        self.resize_grip.bind("<ButtonPress-1>", self._start_resize)
        self.resize_grip.bind("<B1-Motion>", self._do_resize)
        self.resize_grip.bind("<ButtonRelease-1>", lambda _e: self._save_settings())
        self.resize_grip.bind("<Double-Button-1>", self._reset_size)
        self.tip.attach(self.resize_grip, "Drag to resize width • Double-click to reset")

    def _build_controls_tab(self, parent: tk.Frame) -> None:
        self.drop_banner_host = tk.Frame(parent, bg=self.BG)
        self._last_drop_sig: tuple = ()

        grid = tk.Frame(parent, bg=self.BG)
        grid.pack(fill="x")
        grid.columnconfigure(0, weight=1, uniform="btn")
        grid.columnconfigure(1, weight=1, uniform="btn")

        tiles = [
            (0, 0, "⊞", "Tile Grid", "Auto grid", "#F8FAFC", self.IOS_BLUE,
             "Shows and arranges all Roblox windows into a balanced grid grouped by Team.",
             lambda: self._run_action("Arranging grid…", self._act_tile, False)),
            (0, 1, "▦", "Micro Grid", "8 per row", "#F8FAFC", self.IOS_BLUE,
             "Shows and packs 8 Roblox windows per row grouped by Team (auto-adjusts as clients join/leave).",
             lambda: self._run_action("Arranging 8/row grid…", self._act_tile, True)),
            (1, 0, "▁", "Hide All", "Save CPU/RAM", "#38BDF8", self.IOS_BLUE,
             "Hides all Roblox windows off screen & taskbar (Headless ON) to save CPU/RAM while Anti-AFK keeps running.",
             lambda: self._run_action("Hiding all clients…", self._act_window, "minimize")),
            (1, 1, "▢", "Show All", "Align 8/row", "#F8FAFC", self.IOS_BLUE,
             "Turns Headless OFF, brings back all Roblox windows, and aligns them neatly into 8 per row.",
             lambda: self._run_action("Showing all clients…", self._act_window, "restore")),
            (2, 0, "❄", "Limit CPU", "Apply cap", "#38BDF8", self.IOS_BLUE,
             "Applies your Tuning CPU Cap % + Efficiency Mode to all running clients.",
             lambda: self._run_action("Applying CPU limit…", self._act_trim_cpu)),
            (2, 1, "⚡", "Free RAM", "Clear RAM", "#22C55E", self.IOS_GREEN,
             "Frees unused RAM from every running Roblox client.",
             lambda: self._run_action("Cleaning RAM…", self._act_trim_all)),
        ]
        for r, c, icon, title, sub, acc, tint, tip_txt, fn in tiles:
            b = GlassTileButton(
                grid, icon=icon, title=title, subtitle=sub, command=fn,
                parent_bg=self.BG, accent=acc, badge_tint=tint,
            )
            b.grid(row=r, column=c, sticky="nsew", padx=(0 if c == 0 else 3, 3 if c == 0 else 0), pady=3)
            self.tip.attach(b, tip_txt)

        afk_pill = GlassPillAction(
            parent, icon="☾", title="AFK Farm Mode", right_tag="One-Click AFK Setup",
            command=lambda: self._run_action("Starting AFK Farm Mode…", self._act_afk_mode),
            parent_bg=self.BG, fill_idle="#16243B", fill_hover="#1E3252",
            border_idle="#2D4A77", border_hover=self.IOS_SKY, accent=self.IOS_SKY, height=38,
        )
        afk_pill.pack(fill="x", pady=(6, 4))
        self.tip.attach(afk_pill, "One-click AFK setup: applies CPU Cap + Free RAM + turns ON Anti-AFK + aligns 8/row (or keeps clients hidden if Headless is ON).")

        util_row = tk.Frame(parent, bg=self.BG)
        util_row.pack(fill="x", pady=(1, 6))
        for col in range(3):
            util_row.columnconfigure(col, weight=1, uniform="util")

        b_retry = GlassPillAction(
            util_row, "↻", "Retry", "",
            lambda: self._run_action("Retrying dropped clients…", self._act_play_again),
            parent_bg=self.BG, accent=self.TEXT, height=32,
        )
        b_retry.grid(row=0, column=0, sticky="nsew", padx=(0, 2))
        self.tip.attach(b_retry, "Relaunches any accounts in RoALT that disconnected or failed to join.")

        b_uncap = GlassPillAction(
            util_row, "↺", "Full CPU", "",
            lambda: self._run_action("Restoring full CPU…", self._act_uncap_cpu),
            parent_bg=self.BG, accent=self.IOS_SKY, height=32,
        )
        b_uncap.grid(row=0, column=1, sticky="nsew", padx=2)
        self.tip.attach(b_uncap, "Removes CPU limit immediately for smooth manual gameplay.")

        b_fix = GlassPillAction(
            util_row, "⚙", "Fix All", "",
            lambda: self._run_action("Repairing stuck clients…", self._act_autofix_all, False),
            parent_bg=self.BG, accent=self.IOS_AMBER, height=32,
        )
        b_fix.grid(row=0, column=2, sticky="nsew", padx=(2, 0))
        self.tip.attach(b_fix, "Closes stuck/crashed launches, repairs the 4-second Roblox crash bug, retries drops, and re-tunes running clients.")

        afk_wrap = tk.Frame(parent, bg=self.GLASS_BORDER, padx=1, pady=1)
        afk_wrap.pack(fill="x")
        afk_card = tk.Frame(afk_wrap, bg=self.GLASS, padx=10, pady=7)
        afk_card.pack(fill="x")

        afk_left = tk.Frame(afk_card, bg=self.GLASS)
        afk_left.pack(side="left", fill="x", expand=True)
        tk.Label(afk_left, text="Anti-AFK Guard", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        self.afk_sub = tk.Label(
            afk_left,
            text="Active • Keeps clients from 20m kick" if self.anti_afk_enabled else "Off • Idle kick protection paused",
            fg=self.IOS_GREEN if self.anti_afk_enabled else self.MUTED,
            bg=self.GLASS, font=("Segoe UI", 8), anchor="w",
        )
        self.afk_sub.pack(fill="x")

        self.afk_toggle = GlassToggle(
            afk_card, initial=self.anti_afk_enabled,
            on_toggle=lambda: self._run_action("Toggling Anti-AFK…", self._act_toggle_afk),
            bg_color=self.GLASS, on_color=self.IOS_GREEN,
        )
        self.afk_toggle.pack(side="right", padx=(6, 0))
        self.tip.attach(self.afk_toggle, "Prevents Roblox's 20-minute idle disconnect on all clients (works while visible AND while hidden in Headless).")

        b_pulse = GlassMiniButton(
            afk_card, "Test",
            lambda: self._run_action("Sending Anti-AFK pulse…", self._act_pulse_now),
            parent_bg=self.GLASS, fill_idle="#222B3C", fill_hover="#2F3B52",
            border_idle="#384763", text_color=self.IOS_SKY, width=42, height=22, radius=7, font_size=8,
        )
        b_pulse.pack(side="right", padx=(4, 0))
        self.tip.attach(b_pulse, "Send an immediate Anti-AFK keep-alive tap to every running Roblox window right now.")

        hl_ctrl_wrap = tk.Frame(parent, bg=self.GLASS_BORDER, padx=1, pady=1)
        hl_ctrl_wrap.pack(fill="x", pady=(6, 0))
        hl_ctrl_card = tk.Frame(hl_ctrl_wrap, bg=self.GLASS, padx=10, pady=7)
        hl_ctrl_card.pack(fill="x")

        hl_ctrl_left = tk.Frame(hl_ctrl_card, bg=self.GLASS)
        hl_ctrl_left.pack(side="left", fill="x", expand=True)
        tk.Label(hl_ctrl_left, text="Headless Mode", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        self.headless_ctrl_sub = tk.Label(
            hl_ctrl_left,
            text=f"ON ({self._headless_mode_tag()}) • Auto-hiding" if self.headless_enabled else "OFF • Windows visible on screen",
            fg=self.IOS_SKY if self.headless_enabled else self.MUTED,
            bg=self.GLASS, font=("Segoe UI", 8), anchor="w",
        )
        self.headless_ctrl_sub.pack(fill="x")

        self.headless_toggle_ctrl = GlassToggle(
            hl_ctrl_card, initial=self.headless_enabled,
            on_toggle=lambda: self._run_action("Toggling Headless Mode…", self._act_toggle_headless),
            bg_color=self.GLASS, on_color=self.IOS_SKY,
        )
        self.headless_toggle_ctrl.pack(side="right", padx=(6, 0))
        self.tip.attach(self.headless_toggle_ctrl, "Hides Roblox windows from screen & taskbar to save CPU/RAM. Anti-AFK continues working automatically.")

        b_hl_list = GlassMiniButton(
            hl_ctrl_card, "Setup",
            lambda: self.seg_bar.set_index(2, trigger=True),
            parent_bg=self.GLASS, fill_idle="#222B3C", fill_hover="#2F3B52",
            border_idle="#384763", text_color=self.IOS_SKY, width=44, height=22, radius=7, font_size=8,
        )
        b_hl_list.pack(side="right", padx=(4, 0))
        self.tip.attach(b_hl_list, "Open Tuning → Headless Mode to switch Speed (Ultra/Fast/Turbo) or show/hide single accounts.")

    def _build_teams_tab(self, parent: tk.Frame) -> None:
        hdr = tk.Frame(parent, bg=self.BG)
        hdr.pack(fill="x", pady=(0, 4))
        self.teams_count_lbl = tk.Label(hdr, text="Check teams to queue", fg=self.MUTED, bg=self.BG, font=("Segoe UI", 8), anchor="w")
        self.teams_count_lbl.pack(side="left")

        sel_clear = tk.Label(hdr, text="Clear", fg=self.MUTED, bg=self.BG, font=("Segoe UI Semibold", 8), cursor="hand2")
        sel_clear.pack(side="right", padx=(6, 0))
        sel_clear.bind("<Button-1>", lambda _e: self._clear_queue_selection())
        self.tip.attach(sel_clear, "Uncheck all teams in the launch queue.")

        sel_sync = tk.Label(hdr, text="↻ Sync", fg=self.IOS_SKY, bg=self.BG, font=("Segoe UI Semibold", 8), cursor="hand2")
        sel_sync.pack(side="right", padx=(4, 4))
        sel_sync.bind("<Button-1>", lambda _e: self._run_action("Syncing teams from RoALT…", self._act_sync_teams_now))
        self.tip.attach(sel_sync, "Immediately sync teams, accounts, and badges from RoALT.")

        self.teams_list_host = tk.Frame(parent, bg=self.BG)
        self.teams_list_host.pack(fill="both", expand=True)

        # Multi-Team Queue Control Bar (Custom Delay sec/min + Run/Cancel Queue)
        q_wrap = tk.Frame(parent, bg=self.GLASS_BORDER, padx=1, pady=1)
        q_wrap.pack(fill="x", pady=(6, 5))
        q_bar = tk.Frame(q_wrap, bg=self.GLASS, padx=8, pady=6)
        q_bar.pack(fill="x")

        tk.Label(q_bar, text="Delay:", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI Semibold", 8)).pack(side="left")

        self.q_delay_var = tk.StringVar(value=str(self.queue_delay_val))
        q_entry = tk.Entry(
            q_bar, textvariable=self.q_delay_var, width=4,
            bg="#131620", fg=self.TEXT, insertbackground=self.IOS_SKY,
            relief="flat", highlightthickness=1, highlightbackground="#353D52",
            highlightcolor=self.IOS_SKY, font=("Segoe UI Semibold", 8), justify="center",
        )
        q_entry.pack(side="left", padx=(4, 3), ipady=2)
        self._setup_smart_entry(q_entry, self._sync_queue_delay, lambda: self.q_delay_var.set(str(self.queue_delay_val)))
        self.tip.attach(q_entry, "Wait time between each team in the queue (helps prevent Roblox account lock bursts).")

        self.q_unit_btn = GlassMiniButton(
            q_bar, self.queue_delay_unit, self._toggle_queue_unit,
            parent_bg=self.GLASS, fill_idle="#262C3C", fill_hover="#363F56",
            border_idle="#3C455C", text_color=self.IOS_SKY, width=34, height=22, radius=7, font_size=7,
        )
        self.q_unit_btn.pack(side="left", padx=(0, 6))
        self.tip.attach(self.q_unit_btn, "Click to switch delay unit between seconds (sec) and minutes (min).")

        self.q_run_btn = GlassMiniButton(
            q_bar, "▶ Run Queue", self._toggle_team_queue,
            parent_bg=self.GLASS, fill_idle=self.IOS_BLUE, fill_hover="#3399FF",
            border_idle="#4DA6FF", text_color="#FFFFFF", width=96, height=24, radius=8, font_size=8,
        )
        self.q_run_btn.pack(side="right")
        self.tip.attach(self.q_run_btn, "Check teams above, set delay (e.g. 30 sec), then click to launch them one by one automatically!")

        # Pinned Global Hold to Close All Clients
        b_stop_all = GlassHoldButton(
            parent, text="■  Hold to Close All Clients",
            command=lambda: self._run_action("Stopping all clients…", self._act_stop_all),
            hold_ms=1400, parent_bg=self.BG, width=240, height=32, radius=11, font_size=8,
            on_hold_change=lambda v: setattr(self, "_is_holding_btn", v),
        )
        b_stop_all.pack(fill="x")
        self.tip.attach(b_stop_all, "Press and hold for 1.4s to close every running Roblox window.")

    def _build_tuning_tab(self, parent: tk.Frame) -> None:
        # Scrollable Tuning container with sleek SlimScrollbar so nothing is ever cut off or hidden!
        scroll_host = tk.Frame(parent, bg=self.BG)
        scroll_host.pack(fill="both", expand=True)

        canvas = tk.Canvas(scroll_host, bg=self.BG, height=350, highlightthickness=0)
        vbar = SlimScrollbar(scroll_host, command=canvas.yview, bg_color=self.BG, width=7)
        canvas.configure(yscrollcommand=vbar.set)
        vbar.pack(side="right", fill="y", padx=(3, 0))
        canvas.pack(side="left", fill="both", expand=True)

        inner = tk.Frame(canvas, bg=self.BG)
        wid = canvas.create_window((0, 0), window=inner, anchor="nw")
        inner.bind("<Configure>", lambda _e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.bind("<Configure>", lambda e: canvas.itemconfigure(wid, width=e.width))

        def on_wheel(e):
            self.tip.hide()
            canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")

        canvas.bind("<MouseWheel>", on_wheel)
        self._headless_wheel_fn = on_wheel

        # --- SECTION: HEADLESS MODE ---
        tk.Label(inner, text="HEADLESS MODE", fg=self.MUTED, bg=self.BG, font=("Segoe UI Semibold", 7), anchor="w").pack(fill="x", pady=(0, 3))

        hl_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        hl_wrap.pack(fill="x", pady=(0, 8))
        hl_card = tk.Frame(hl_wrap, bg=self.GLASS, padx=10, pady=8)
        hl_card.pack(fill="x")

        hl_hdr = tk.Frame(hl_card, bg=self.GLASS)
        hl_hdr.pack(fill="x")
        tk.Label(hl_hdr, text="Auto-Hide Roblox Windows", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(side="left")
        self.headless_toggle_tuning = GlassToggle(
            hl_hdr, initial=self.headless_enabled,
            on_toggle=lambda: self._run_action("Toggling Headless Mode…", self._act_toggle_headless),
            bg_color=self.GLASS, on_color=self.IOS_SKY,
        )
        self.headless_toggle_tuning.pack(side="right")
        self.tip.attach(self.headless_toggle_tuning, "Automatically hides running Roblox windows off screen & taskbar to save CPU/RAM while Anti-AFK stays active.")

        self.headless_tuning_sub = tk.Label(
            hl_card,
            text=f"ON • {self._headless_mode_tag()} mode (check every {self.headless_scan_interval}s)" if self.headless_enabled else "Hides windows to save PC resources (Anti-AFK stays ON)",
            fg=self.IOS_SKY if self.headless_enabled else self.MUTED,
            bg=self.GLASS, font=("Segoe UI", 8), anchor="w", justify="left", wraplength=286,
        )
        self.headless_tuning_sub.pack(fill="x", pady=(2, 6))

        hl_mode_row = tk.Frame(hl_card, bg=self.GLASS)
        hl_mode_row.pack(fill="x", pady=(0, 3))
        tk.Label(hl_mode_row, text="Mode", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI Semibold", 8)).pack(side="left")

        self._hl_mode_btns: dict[str, GlassMiniButton] = {}
        mode_defs = [
            ("turbo", "Turbo", "Full speed while hidden (no CPU cap, stays awake off-screen) — smooth gameplay & UI in any Roblox game."),
            ("fast", "Fast", "Balanced while hidden (stays awake off-screen + Efficiency Mode) — smooth UI & animations with lower CPU."),
            ("ultra", "Ultra", "Max CPU & RAM savings (minimizes + hides + Efficiency Mode) — best for pure AFK farming with 30–70+ accounts."),
        ]
        for mkey, mlabel, mtip in mode_defs:
            mb = GlassMiniButton(
                hl_mode_row, mlabel,
                lambda mk=mkey: self._run_action(f"Headless → {mk.title()}…", self._act_set_headless_mode, mk),
                parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
                border_idle="#364259", text_color=self.TEXT, width=52, height=22, radius=7, font_size=8,
            )
            mb.pack(side="right", padx=(3, 0))
            self.tip.attach(mb, mtip)
            self._hl_mode_btns[mkey] = mb

        self.headless_mode_hint = tk.Label(
            hl_card, text="", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 7), anchor="w",
        )
        self.headless_mode_hint.pack(fill="x", pady=(0, 6))
        self._update_headless_mode_btns()

        hl_ctrl_row = tk.Frame(hl_card, bg=self.GLASS)
        hl_ctrl_row.pack(fill="x", pady=(0, 6))
        tk.Label(hl_ctrl_row, text="Scan", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI Semibold", 8)).pack(side="left")

        b_hl_minus = GlassMiniButton(
            hl_ctrl_row, "−", lambda: self._step_headless_interval(-1),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=22, height=22, radius=6, font_size=9,
            repeat=True,
        )
        b_hl_minus.pack(side="left", padx=(5, 2))
        self.tip.attach(b_hl_minus, "Check for new windows more often.")

        self.hl_interval_var = tk.StringVar(value=str(self.headless_scan_interval))
        hl_entry = tk.Entry(
            hl_ctrl_row, textvariable=self.hl_interval_var, width=3,
            bg="#0F1219", fg=self.TEXT, insertbackground=self.IOS_SKY,
            relief="flat", highlightthickness=1, highlightbackground="#334059",
            highlightcolor=self.IOS_SKY, font=("Segoe UI Semibold", 8), justify="center",
        )
        hl_entry.pack(side="left", ipady=1)
        self._setup_smart_entry(
            hl_entry,
            lambda: self._apply_headless_interval_from_entry(force=False),
            lambda: self.hl_interval_var.set(str(self.headless_scan_interval)),
        )
        self.tip.attach(hl_entry, "How often (2–120 seconds) Headless checks for newly opened Roblox windows.")

        b_hl_plus = GlassMiniButton(
            hl_ctrl_row, "+", lambda: self._step_headless_interval(1),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=22, height=22, radius=6, font_size=9,
            repeat=True,
        )
        b_hl_plus.pack(side="left", padx=(2, 3))
        self.tip.attach(b_hl_plus, "Check for new windows less often.")
        tk.Label(hl_ctrl_row, text="sec", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 8)).pack(side="left")

        b_hl_show = GlassMiniButton(
            hl_ctrl_row, "Show All",
            lambda: self._run_action("Showing all clients…", self._act_headless_show_all),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=56, height=22, radius=7, font_size=8,
        )
        b_hl_show.pack(side="right")
        self.tip.attach(b_hl_show, "Turn Headless OFF, show all Roblox windows, and align them into 8 per row.")

        b_hl_hide = GlassMiniButton(
            hl_ctrl_row, "Hide All",
            lambda: self._run_action("Hiding all clients…", self._act_headless_hide_all),
            parent_bg=self.GLASS, fill_idle=self.IOS_BLUE, fill_hover="#3B82F6",
            border_idle="#60A5FA", text_color="#FFFFFF", width=54, height=22, radius=7, font_size=8,
        )
        b_hl_hide.pack(side="right", padx=(0, 4))
        self.tip.attach(b_hl_hide, "Turn Headless ON and hide every running Roblox window right now.")

        hl_list_box = tk.Frame(hl_card, bg="#0B0E14", highlightthickness=1, highlightbackground="#252E40", padx=3, pady=3)
        hl_list_box.pack(fill="x")
        hl_list_canvas = tk.Canvas(hl_list_box, bg="#0B0E14", height=32, highlightthickness=0)
        hl_vbar = SlimScrollbar(hl_list_box, command=hl_list_canvas.yview, bg_color="#0B0E14", width=6)
        hl_list_canvas.configure(yscrollcommand=hl_vbar.set)
        hl_vbar.pack(side="right", fill="y", padx=(2, 0))
        hl_list_canvas.pack(side="left", fill="both", expand=True)
        hl_list_inner = tk.Frame(hl_list_canvas, bg="#0B0E14")
        hl_list_wid = hl_list_canvas.create_window((0, 0), window=hl_list_inner, anchor="nw")
        hl_list_inner.bind("<Configure>", lambda _e: hl_list_canvas.configure(scrollregion=hl_list_canvas.bbox("all")))
        hl_list_canvas.bind("<Configure>", lambda e: hl_list_canvas.itemconfigure(hl_list_wid, width=e.width))

        def on_hl_list_wheel(e):
            self.tip.hide()
            if hl_list_inner.winfo_reqheight() > hl_list_canvas.winfo_height() + 2:
                hl_list_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")
                return "break"
            on_wheel(e)
            return None

        hl_list_canvas.bind("<MouseWheel>", on_hl_list_wheel)
        self._headless_wheel_fn = on_hl_list_wheel
        self._headless_list_canvas = hl_list_canvas
        self._headless_list_frame = hl_list_inner
        tk.Label(hl_list_inner, text="No Roblox clients running", fg=self.MUTED, bg="#0B0E14", font=("Segoe UI", 8), pady=9).pack(fill="x")

        # --- SECTION: PERFORMANCE LIMITS ---
        tk.Label(inner, text="PERFORMANCE LIMITS", fg=self.MUTED, bg=self.BG, font=("Segoe UI Semibold", 7), anchor="w").pack(fill="x", pady=(2, 3))

        # 1. FPS Limit Card
        fps_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        fps_wrap.pack(fill="x", pady=(0, 6))
        fps_card = tk.Frame(fps_wrap, bg=self.GLASS, padx=10, pady=8)
        fps_card.pack(fill="x")

        fps_top = tk.Frame(fps_card, bg=self.GLASS)
        fps_top.pack(fill="x")
        tk.Label(fps_top, text="FPS Limit", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(side="left")
        tk.Label(fps_top, text=" 5–360 (0=Off)", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 7)).pack(side="left")

        b_fps = GlassMiniButton(
            fps_top, "Save", lambda: self._apply_fps_from_entry(force=True),
            parent_bg=self.GLASS, fill_idle=self.IOS_BLUE, fill_hover="#3B82F6",
            border_idle="#60A5FA", text_color="#FFFFFF", width=44, height=24, radius=8,
        )
        b_fps.pack(side="right")
        self.tip.attach(b_fps, "Saves the max frame rate used when launching clients or running Team Queue.")

        b_fps_plus = GlassMiniButton(
            fps_top, "+", lambda: self._step_fps(1),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=22, height=24, radius=7, font_size=9,
            repeat=True,
        )
        b_fps_plus.pack(side="right", padx=(2, 4))
        self.tip.attach(b_fps_plus, "Increase FPS limit (click or hold).")

        self.fps_var = tk.StringVar(value=str(self.custom_fps))
        fps_entry = tk.Entry(
            fps_top, textvariable=self.fps_var, width=4,
            bg="#0F1219", fg=self.TEXT, insertbackground=self.IOS_SKY,
            relief="flat", highlightthickness=1, highlightbackground="#334059",
            highlightcolor=self.IOS_SKY, font=("Segoe UI Semibold", 9), justify="center",
        )
        fps_entry.pack(side="right", padx=2, ipady=2)
        self._setup_smart_entry(
            fps_entry,
            lambda: self._apply_fps_from_entry(force=False),
            lambda: self.fps_var.set(str(self.custom_fps)),
        )
        self.tip.attach(fps_entry, "Type an FPS cap (5–360, or 0 for uncapped) and press Enter.")

        b_fps_minus = GlassMiniButton(
            fps_top, "−", lambda: self._step_fps(-1),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=22, height=24, radius=7, font_size=9,
            repeat=True,
        )
        b_fps_minus.pack(side="right", padx=(0, 2))
        self.tip.attach(b_fps_minus, "Decrease FPS limit (click or hold).")
        tk.Label(
            fps_card, text="Applies on next client launch & Team Queue (lower FPS = less GPU)",
            fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 8), anchor="w", justify="left", wraplength=286,
        ).pack(fill="x", pady=(4, 0))

        # 2. Live CPU Cap % Card
        cpu_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        cpu_wrap.pack(fill="x", pady=(0, 6))
        cpu_card = tk.Frame(cpu_wrap, bg=self.GLASS, padx=10, pady=8)
        cpu_card.pack(fill="x")

        cpu_top = tk.Frame(cpu_card, bg=self.GLASS)
        cpu_top.pack(fill="x")
        tk.Label(cpu_top, text="CPU Cap %", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(side="left")
        tk.Label(cpu_top, text=" 1–100 / Off", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 7)).pack(side="left")

        b_cpu = GlassMiniButton(
            cpu_top, "Apply", lambda: self._apply_cpu_from_entry(force=True),
            parent_bg=self.GLASS, fill_idle="#16A34A", fill_hover="#22C55E",
            border_idle="#4ADE80", text_color="#FFFFFF", width=46, height=24, radius=8,
        )
        b_cpu.pack(side="right")
        self.tip.attach(b_cpu, "Limits max CPU % per running client immediately via RoALT.")

        b_cpu_plus = GlassMiniButton(
            cpu_top, "+", lambda: self._step_cpu(1),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=22, height=24, radius=7, font_size=9,
            repeat=True,
        )
        b_cpu_plus.pack(side="right", padx=(2, 4))
        self.tip.attach(b_cpu_plus, "Increase CPU cap % (click or hold).")

        self.cpu_var = tk.StringVar(value="Off" if self.custom_cpu_cap is None else str(self.custom_cpu_cap))
        cpu_entry = tk.Entry(
            cpu_top, textvariable=self.cpu_var, width=4,
            bg="#0F1219", fg=self.TEXT, insertbackground=self.IOS_GREEN,
            relief="flat", highlightthickness=1, highlightbackground="#334059",
            highlightcolor=self.IOS_GREEN, font=("Segoe UI Semibold", 9), justify="center",
        )
        cpu_entry.pack(side="right", padx=2, ipady=2)
        self._setup_smart_entry(
            cpu_entry,
            lambda: self._apply_cpu_from_entry(force=False),
            lambda: self.cpu_var.set("Off" if self.custom_cpu_cap is None else str(self.custom_cpu_cap)),
        )
        self.tip.attach(cpu_entry, "Type 1–100 (or 0/Off) to cap CPU per client in real time.")

        b_cpu_minus = GlassMiniButton(
            cpu_top, "−", lambda: self._step_cpu(-1),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.TEXT, width=22, height=24, radius=7, font_size=9,
            repeat=True,
        )
        b_cpu_minus.pack(side="right", padx=(0, 2))
        self.tip.attach(b_cpu_minus, "Decrease CPU cap % (click or hold).")
        tk.Label(
            cpu_card, text="Applies live now & automatically to newly joined clients",
            fg=self.IOS_GREEN, bg=self.GLASS, font=("Segoe UI", 8), anchor="w", justify="left", wraplength=286,
        ).pack(fill="x", pady=(4, 0))

        # 3. Quick Presets
        tk.Label(inner, text="QUICK PRESETS", fg=self.MUTED, bg=self.BG, font=("Segoe UI Semibold", 7), anchor="w").pack(fill="x", pady=(2, 3))

        p1 = GlassPillAction(inner, "❄", "Max Alts (30–70+)", "5 FPS • 2% CPU", lambda: self._apply_profile(5, 2), parent_bg=self.BG, accent=self.IOS_SKY, height=32)
        p1.pack(fill="x", pady=2)
        self.tip.attach(p1, "Lowest CPU preset for 30–70+ accounts: 2% live CPU cap + 5 FPS on next launch.")

        p2 = GlassPillAction(inner, "⚖", "Balanced (15–30 alts)", "10 FPS • 5% CPU", lambda: self._apply_profile(10, 5), parent_bg=self.BG, accent=self.IOS_GREEN, height=32)
        p2.pack(fill="x", pady=2)
        self.tip.attach(p2, "Smooth farm preset for 15–30 accounts: 5% live CPU cap + 10 FPS on next launch.")

        p3 = GlassPillAction(inner, "⚡", "Full Speed (Play)", "60 FPS • No Cap", lambda: self._apply_profile(60, None), parent_bg=self.BG, accent=self.IOS_AMBER, height=32)
        p3.pack(fill="x", pady=(2, 6))
        self.tip.attach(p3, "Removes CPU cap immediately and saves 60 FPS for normal gameplay.")

        # --- SECTION: SHORTCUTS & SYSTEM ---
        tk.Label(inner, text="SHORTCUTS & SYSTEM", fg=self.MUTED, bg=self.BG, font=("Segoe UI Semibold", 7), anchor="w").pack(fill="x", pady=(2, 3))

        hk_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        hk_wrap.pack(fill="x", pady=(0, 6))
        hk_card = tk.Frame(hk_wrap, bg=self.GLASS, padx=10, pady=8)
        hk_card.pack(fill="x")

        hk_hdr = tk.Frame(hk_card, bg=self.GLASS)
        hk_hdr.pack(fill="x", pady=(0, 5))
        tk.Label(hk_hdr, text="Global Hotkeys", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(side="left")
        tk.Label(hk_hdr, text="Click box & press key", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 7), anchor="e").pack(side="right")

        self.hk_boxes: dict[str, HotkeyRecorderBox] = {}
        hk_rows = [
            ("show_all", "Show All Windows", "Show all clients & align 8 per row from anywhere."),
            ("hide_all", "Hide All (Headless)", "Hide all clients into Headless Mode from anywhere."),
            ("align_all", "Tile Grid", "Arrange all clients into a balanced team grid."),
            ("micro_align", "Micro Grid (8/row)", "Arrange all clients into 8 per row grouped by team."),
        ]
        for key_id, label, tip_t in hk_rows:
            r = tk.Frame(hk_card, bg=self.GLASS)
            r.pack(fill="x", pady=2)
            tk.Label(r, text=label, fg="#CBD5E1", bg=self.GLASS, font=("Segoe UI", 8), anchor="w").pack(side="left")
            box = HotkeyRecorderBox(
                r, self.hotkeys.get(key_id, "Off"),
                lambda val, kid=key_id: self._on_hotkey_edited(kid, val),
                on_focus_in=self.hotkey_mgr.stop,
                on_focus_out=self._apply_hotkeys_silent,
            )
            box.pack(side="right", ipady=2)
            self.hk_boxes[key_id] = box
            self.tip.attach(box, f"{tip_t} Press Backspace to turn off.")

        # Human-Like Anti-AFK Toggle (pack toggle FIRST so label frame can never squeeze/clip it)
        hafk_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        hafk_wrap.pack(fill="x", pady=(0, 5))
        hafk_card = tk.Frame(hafk_wrap, bg=self.GLASS, padx=10, pady=7)
        hafk_card.pack(fill="x")
        self.human_afk_toggle = GlassToggle(hafk_card, initial=self.human_afk_enabled, on_toggle=self._toggle_human_afk, bg_color=self.GLASS, on_color=self.IOS_GREEN)
        self.human_afk_toggle.pack(side="right", padx=(8, 0))
        self.tip.attach(self.human_afk_toggle, "Staggers Anti-AFK triggers per account (never simultaneous) and varies camera/mouse durations in place without moving your character.")
        hafk_left = tk.Frame(hafk_card, bg=self.GLASS)
        hafk_left.pack(side="left", fill="x", expand=True)
        tk.Label(hafk_left, text="Human-Like Anti-AFK", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        tk.Label(hafk_left, text="Staggered per-alt triggers & varied camera", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 8), anchor="w").pack(fill="x")

        # Window Team Labels Toggle (pack toggle FIRST so label frame can never squeeze/clip it)
        bdg_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        bdg_wrap.pack(fill="x", pady=(0, 5))
        bdg_card = tk.Frame(bdg_wrap, bg=self.GLASS, padx=10, pady=7)
        bdg_card.pack(fill="x")
        self.badge_toggle = GlassToggle(bdg_card, initial=self.badges_enabled, on_toggle=self._toggle_badges, bg_color=self.GLASS, on_color=self.IOS_BLUE)
        self.badge_toggle.pack(side="right", padx=(8, 0))
        self.tip.attach(self.badge_toggle, "Displays a clean Username + Team tag on each visible Roblox window titlebar.")
        bdg_left = tk.Frame(bdg_card, bg=self.GLASS)
        bdg_left.pack(side="left", fill="x", expand=True)
        tk.Label(bdg_left, text="Window Team Tags", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        tk.Label(bdg_left, text="Show account & team on titlebar", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 8), anchor="w").pack(fill="x")

        # Auto-Start with Windows Toggle (pack toggle FIRST so label frame can never squeeze/clip it)
        as_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        as_wrap.pack(fill="x", pady=(0, 5))
        as_card = tk.Frame(as_wrap, bg=self.GLASS, padx=10, pady=7)
        as_card.pack(fill="x")
        self.autostart_toggle = GlassToggle(as_card, initial=self.autostart_enabled, on_toggle=self._toggle_autostart, bg_color=self.GLASS, on_color=self.IOS_GREEN)
        self.autostart_toggle.pack(side="right", padx=(8, 0))
        self.tip.attach(self.autostart_toggle, "Automatically starts SongzaALTS when you sign in to Windows.")
        as_left = tk.Frame(as_card, bg=self.GLASS)
        as_left.pack(side="left", fill="x", expand=True)
        tk.Label(as_left, text="Start with Windows", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        tk.Label(as_left, text="Launch automatically on boot", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 8), anchor="w").pack(fill="x")

        # Auto-Update & Desktop Shortcut Card
        up_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
        up_wrap.pack(fill="x", pady=(0, 2))
        up_card = tk.Frame(up_wrap, bg=self.GLASS, padx=10, pady=7)
        up_card.pack(fill="x")
        b_upd = GlassMiniButton(
            up_card, "↻ Update",
            lambda: self._run_action("Checking for updates…", self._act_check_update),
            parent_bg=self.GLASS, fill_idle=self.IOS_BLUE, fill_hover="#3B82F6",
            border_idle="#60A5FA", text_color="#FFFFFF", width=58, height=24, radius=8, font_size=8,
        )
        b_upd.pack(side="right", padx=(4, 0))
        self.tip.attach(b_upd, "Downloads the latest SongzaALTS update from GitHub and restarts seamlessly without losing settings.")

        b_lnk = GlassMiniButton(
            up_card, "★ Icon",
            lambda: self._run_action("Adding Desktop icon…", create_desktop_shortcut),
            parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.IOS_SKY, width=50, height=24, radius=8, font_size=8,
        )
        b_lnk.pack(side="right", padx=(4, 0))
        self.tip.attach(b_lnk, "Creates a SongzaALTS shortcut icon on your Windows Desktop.")

        up_left = tk.Frame(up_card, bg=self.GLASS)
        up_left.pack(side="left", fill="x", expand=True)
        tk.Label(up_left, text="App Update & Icon", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        tk.Label(up_left, text="Update app or add icon", fg=self.MUTED, bg=self.GLASS, font=("Segoe UI", 8), anchor="w").pack(fill="x")

        bind_mousewheel_tree(inner, on_wheel, skip={hl_list_canvas, hl_vbar})

    def _build_logs_tab(self, parent: tk.Frame) -> None:
        # Top Health + Auto-Heal Card
        ah_wrap = tk.Frame(parent, bg=self.GLASS_BORDER, padx=1, pady=1)
        ah_wrap.pack(fill="x", pady=(0, 6))
        ah_card = tk.Frame(ah_wrap, bg=self.GLASS, padx=10, pady=7)
        ah_card.pack(fill="x")

        ah_left = tk.Frame(ah_card, bg=self.GLASS)
        ah_left.pack(side="left", fill="x", expand=True)
        tk.Label(ah_left, text="Auto-Heal Monitor", fg=self.TEXT, bg=self.GLASS, font=("Segoe UI Semibold", 9), anchor="w").pack(fill="x")
        self._console_health_lbl = tk.Label(ah_left, text="Checking running clients…", fg=self.IOS_GREEN, bg=self.GLASS, font=("Segoe UI", 8), anchor="w")
        self._console_health_lbl.pack(fill="x")

        self.autoheal_toggle = GlassToggle(
            ah_card, initial=self.auto_heal_enabled, on_toggle=self._toggle_auto_heal,
            bg_color=self.GLASS, on_color=self.IOS_AMBER,
        )
        self.autoheal_toggle.pack(side="right", padx=(8, 0))
        self.tip.attach(
            self.autoheal_toggle,
            "Automatically repairs stuck starting windows, disconnects, and 4s launch crashes in the background (never re-opens clients you closed).",
        )

        # Live Console Output Box with SlimScrollbar
        con_wrap = tk.Frame(parent, bg=self.GLASS_BORDER, padx=1, pady=1)
        con_wrap.pack(fill="both", expand=True, pady=(0, 6))
        con_inner = tk.Frame(con_wrap, bg="#0B0E14", padx=6, pady=6)
        con_inner.pack(fill="both", expand=True)

        txt = tk.Text(
            con_inner, height=15, width=34, bg="#0B0E14", fg="#E2E8F0",
            insertbackground="#38BDF8", relief="flat", bd=0, highlightthickness=0,
            font=("Consolas", 8), wrap="word", state="disabled", cursor="arrow",
            spacing1=2, spacing3=2,
        )
        con_bar = SlimScrollbar(con_inner, command=txt.yview, bg_color="#0B0E14", width=6)
        txt.configure(yscrollcommand=con_bar.set)
        con_bar.pack(side="right", fill="y", padx=(4, 0))
        txt.pack(side="left", fill="both", expand=True)

        txt.tag_configure("ts", foreground="#64748B")
        txt.tag_configure("badge_ok", foreground="#22C55E", font=("Consolas", 8, "bold"))
        txt.tag_configure("badge_info", foreground="#38BDF8", font=("Consolas", 8, "bold"))
        txt.tag_configure("badge_warn", foreground="#F59E0B", font=("Consolas", 8, "bold"))
        txt.tag_configure("badge_err", foreground="#EF4444", font=("Consolas", 8, "bold"))
        txt.tag_configure("badge_dim", foreground="#94A3B8")
        txt.tag_configure("ok", foreground="#BBF7D0")
        txt.tag_configure("info", foreground="#E2E8F0")
        txt.tag_configure("warn", foreground="#FDE68A")
        txt.tag_configure("err", foreground="#FCA5A5")
        txt.tag_configure("dim", foreground="#94A3B8")
        self._console_text = txt

        # Bottom Console Actions: Fix All + Copy + Clear
        act_row = tk.Frame(parent, bg=self.BG)
        act_row.pack(fill="x")

        b_af = GlassMiniButton(
            act_row, "⚡ Fix All Now",
            lambda: self._run_action("Repairing stuck clients…", self._act_autofix_all, False),
            parent_bg=self.BG, fill_idle="#D97706", fill_hover="#F59E0B",
            border_idle="#FBBF24", text_color="#FFFFFF", width=110, height=26, radius=8, font_size=8,
        )
        b_af.pack(side="left")
        self.tip.attach(b_af, "Repairs stuck starting clients, disconnected windows, and the 4s launch crash bug right now.")

        b_clr = GlassMiniButton(
            act_row, "Clear", self._clear_console,
            parent_bg=self.BG, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color="#CBD5E1", width=52, height=26, radius=8, font_size=8,
        )
        b_clr.pack(side="right")
        self.tip.attach(b_clr, "Clear all log messages.")

        b_cp = GlassMiniButton(
            act_row, "Copy", self._copy_console,
            parent_bg=self.BG, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.IOS_SKY, width=52, height=26, radius=8, font_size=8,
        )
        b_cp.pack(side="right", padx=(0, 4))
        self.tip.attach(b_cp, "Copy all log messages to clipboard.")

    def _log(self, msg: str, level: str = "info") -> None:
        ts = time.strftime("%H:%M:%S")
        clean_msg = re.sub(r"^[✓✕⚠•▶↻❄🔒♥ℹ]+\s*", "", str(msg or "")).strip()
        self._log_lines.append((ts, level, clean_msg))
        if len(self._log_lines) > 250:
            self._log_lines = self._log_lines[-250:]

        badge_map = {
            "ok": (" OK ", "badge_ok"),
            "info": ("INFO", "badge_info"),
            "warn": ("WARN", "badge_warn"),
            "err": ("ALRT", "badge_err"),
            "dim": (" ·  ", "badge_dim"),
        }

        def append_ui():
            if not self._console_text:
                return
            try:
                t = self._console_text
                # Preserve scroll position if user scrolled up to read older logs!
                at_bottom = t.yview()[1] >= 0.97
                lvl = level if level in badge_map else "info"
                b_txt, b_tag = badge_map[lvl]
                t.configure(state="normal")
                t.insert("end", f"{ts} ", "ts")
                t.insert("end", f"{b_txt} ", b_tag)
                t.insert("end", f"{clean_msg}\n", lvl)
                line_count = int(t.index("end-1c").split(".")[0])
                if line_count > 260:
                    t.delete("1.0", f"{line_count - 250}.0")
                if at_bottom:
                    t.see("end")
                t.configure(state="disabled")
            except Exception:
                pass

        try:
            self.root.after(0, append_ui)
        except Exception:
            pass

    def _clear_console(self) -> None:
        self._log_lines.clear()
        if self._console_text:
            self._console_text.configure(state="normal")
            self._console_text.delete("1.0", "end")
            self._console_text.configure(state="disabled")
        self._log("Console cleared.", "dim")

    def _copy_console(self) -> None:
        text = "\n".join(f"[{ts}] {msg}" for ts, _lvl, msg in self._log_lines)
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self._set_toast("Copied logs to clipboard", self.IOS_SKY)
        except Exception:
            pass

    def _toggle_auto_heal(self) -> None:
        self.auto_heal_enabled = not self.auto_heal_enabled
        self.autoheal_toggle.set_state(self.auto_heal_enabled)
        self._save_settings()
        self._log(f"Auto-Heal Monitor {'ENABLED' if self.auto_heal_enabled else 'DISABLED'}.", "ok" if self.auto_heal_enabled else "dim")
        self._set_toast("Auto-Heal ON" if self.auto_heal_enabled else "Auto-Heal OFF", self.IOS_AMBER if self.auto_heal_enabled else self.MUTED)

    def _switch_tab(self, idx: int) -> None:
        self.tip.hide()
        self.active_tab = idx
        for p in self._pages:
            p.pack_forget()
        self._pages[idx].pack(fill="both", expand=True)
        self._fit_height()
        if idx == 1:
            # Defer rebuild slightly so tab pill animation completes smoothly with zero stutter
            self.root.after(90, lambda: self._rebuild_teams_grid() if self.active_tab == 1 else None)
        elif idx == 2:
            self._headless_wake_evt.set()

    # ==================== HOTKEYS & AUTO-START ====================

    def _on_hotkey_edited(self, key_id: str, combo: str) -> None:
        self.hotkeys[key_id] = combo
        self._save_settings()
        failed = self.hotkey_mgr.set_hotkeys(self.hotkeys)
        if failed:
            self._set_toast(f"Hotkey in use: {failed[0]}", self.IOS_ROSE)
        else:
            self._set_toast(f"Hotkey saved: {combo}", self.IOS_GREEN)

    def _apply_hotkeys_silent(self) -> None:
        try:
            self.hotkey_mgr.set_hotkeys(self.hotkeys)
        except Exception:
            pass

    def _on_global_hotkey(self, action: str) -> None:
        # Dispatched from hotkey thread -> schedule safely on UI thread
        if action == "show_all":
            self.root.after(0, lambda: self._run_action("Hotkey: Showing all…", self._act_window, "restore"))
        elif action == "hide_all":
            self.root.after(0, lambda: self._run_action("Hotkey: Hiding all…", self._act_window, "minimize"))
        elif action == "align_all":
            self.root.after(0, lambda: self._run_action("Hotkey: Aligning…", self._act_tile, False))
        elif action == "micro_align":
            self.root.after(0, lambda: self._run_action("Hotkey: Micro aligning…", self._act_tile, True))

    def _toggle_autostart(self) -> None:
        target = not self.autostart_enabled
        try:
            set_autostart_enabled(target)
            self.autostart_enabled = target
            self.autostart_toggle.set_state(target)
            self._set_toast("Start with Windows ON" if target else "Start with Windows OFF", self.IOS_GREEN if target else self.MUTED)
        except Exception as exc:
            self._set_toast(f"Err: {str(exc)[:26]}", self.IOS_ROSE)

    def _act_check_update(self) -> str:
        updated, msg = check_and_apply_update(timeout=8.0)
        if not updated:
            return msg
        self._log(f"↻ {msg} — relaunching SongzaALTS…", "ok")
        self._restarting_for_update = True

        def _relaunch():
            try:
                pyw = sys.executable
                if pyw.lower().endswith("python.exe"):
                    cand = pyw[:-10] + "pythonw.exe"
                    if os.path.exists(cand):
                        pyw = cand
                subprocess.Popen([pyw, os.path.abspath(__file__)], cwd=BASE_DIR)
            except Exception as exc:
                self._restarting_for_update = False
                self._set_toast(f"Relaunch err: {str(exc)[:22]}", self.IOS_ROSE)

        self.root.after(250, _relaunch)
        return "Updated! Relaunching…"

    # ==================== DRAWING & WINDOW HELPERS ====================

    def _draw_toast(self) -> None:
        c = self.toast_canvas
        c.delete("all")
        w = max(80, c.winfo_width() if c.winfo_width() > 1 else 230)
        h = max(24, c.winfo_height() if c.winfo_height() > 1 else 26)
        draw_rounded_rect(c, 1, 1, w - 1, h - 1, 9, fill=self.GLASS, outline=self.GLASS_BORDER, width=1)
        c.create_oval(9, h / 2 - 3, 15, h / 2 + 3, fill=self._toast_col, outline="")
        c.create_text(21, h / 2, text=self._toast_msg, fill=self.TEXT, font=("Segoe UI", 8), anchor="w")

    def _draw_grip(self, col: str) -> None:
        g = self.resize_grip
        g.delete("all")
        g.create_line(6, 20, 16, 10, fill=col, width=1.5)
        g.create_line(10, 20, 16, 14, fill=col, width=1.5)
        g.create_line(14, 20, 16, 18, fill=col, width=1.5)

    def _start_resize(self, event) -> None:
        self._resize_start_x = event.x_root
        self._resize_start_w = self.root.winfo_width()

    def _do_resize(self, event) -> None:
        dx = event.x_root - self._resize_start_x
        new_w = max(self.MIN_W, min(self.MAX_W, self._resize_start_w + dx))
        self._user_width = new_w
        h = self.root.winfo_reqheight()
        self.root.geometry(f"{new_w}x{h}+{self.root.winfo_x()}+{self.root.winfo_y()}")

    def _reset_size(self, _e=None) -> None:
        self._user_width = self.DEFAULT_W
        self._fit_height()
        self._save_settings()
        self._set_toast("Size reset", self.IOS_SKY)

    def _hdr_btn(self, parent: tk.Widget, text: str, cmd: Callable[[], None], hover_fg: str) -> tk.Label:
        lbl = tk.Label(parent, text=text, fg=self.MUTED, bg=self.BG, font=("Segoe UI", 10), width=2, cursor="hand2")
        lbl.bind("<Enter>", lambda _e: lbl.configure(bg="#252A38", fg=hover_fg))
        lbl.bind("<Leave>", lambda _e: lbl.configure(bg=self.BG, fg=self.MUTED))
        lbl.bind("<Button-1>", lambda _e: cmd())
        return lbl

    def _animate_pulse(self) -> None:
        self._pulse_phase = (self._pulse_phase + 0.14) % (2 * math.pi)
        t = (math.sin(self._pulse_phase) + 1.0) / 2.0
        self.orb.delete("all")
        if self._busy or self._queue_running:
            core = self.IOS_AMBER
            glow = lerp_color(self.BG, self.IOS_AMBER, 0.25 + 0.45 * t)
        elif self._connected:
            core = self.IOS_GREEN
            glow = lerp_color(self.BG, self.IOS_GREEN, 0.15 + 0.35 * t)
        else:
            core = self.IOS_ROSE
            glow = lerp_color(self.BG, self.IOS_ROSE, 0.15 + 0.30 * t)
        self.orb.create_oval(1, 1, 13, 13, fill=glow, outline="")
        self.orb.create_oval(4, 4, 10, 10, fill=core, outline="")
        self.root.after(45, self._animate_pulse)

    def _start_drag(self, event) -> None:
        self._drag_x = event.x_root - self.root.winfo_x()
        self._drag_y = event.y_root - self.root.winfo_y()

    def _do_drag(self, event) -> None:
        self.root.geometry(f"+{event.x_root - self._drag_x}+{event.y_root - self._drag_y}")

    def _toggle_ghost(self) -> None:
        self.ghost_mode = not self.ghost_mode
        self._target_alpha = 0.56 if self.ghost_mode else 0.89
        self._fade_to(self._target_alpha)
        self._save_settings()
        self._set_toast("Extra Glass (56%)" if self.ghost_mode else "Frosted Glass (89%)", self.IOS_SKY)

    def _toggle_collapse(self) -> None:
        self.collapsed = not self.collapsed
        if self.collapsed:
            self.body.pack_forget()
            self.collapse_btn.configure(text="+")
        else:
            self.body.pack(fill="both", expand=True, pady=(9, 0))
            self.collapse_btn.configure(text="–")
        self.root.after(10, self._fit_height)

    def _set_toast(self, msg: str, color: Optional[str] = None) -> None:
        def upd():
            self._toast_msg = msg[:36]
            self._toast_col = color or self.IOS_SKY
            self._draw_toast()
        self.root.after(0, upd)

    def _run_action(self, busy_msg: str, fn: Callable, *args) -> None:
        if self._busy:
            self._queued_action = (busy_msg, fn, args)
            self._set_toast(f"Queued: {busy_msg}", self.IOS_SKY)
            return
        self._busy = True
        self._set_toast(busy_msg, self.IOS_AMBER)

        def worker():
            try:
                msg = fn(*args)
                self._set_toast(msg, self.IOS_GREEN)
                self._log(f"✓ {msg}", "ok")
            except Exception as exc:
                self._set_toast(f"Err: {str(exc)[:28]}", self.IOS_ROSE)
                self._log(f"✕ {busy_msg} failed: {str(exc)[:60]}", "err")
            finally:
                self._busy = False
                nxt = getattr(self, "_queued_action", None)
                if nxt is not None:
                    self._queued_action = None
                    self.root.after(20, lambda n=nxt: self._run_action(n[0], n[1], *n[2]))

        threading.Thread(target=worker, daemon=True).start()

    # ==================== TEAMS & SEQUENTIAL QUEUE ====================

    def _norm_team_name(self, name: str) -> str:
        return " ".join(str(name or "").strip().upper().split())

    def _compact_team_key(self, name: str) -> str:
        """Space/punctuation-insensitive team key so 'TEAM B 1' and 'TEAM B1' always stay linked."""
        return re.sub(r"[^A-Z0-9]+", "", str(name or "").upper())

    def _act_sync_teams_now(self) -> str:
        data = self.mcp.call_tool("status", {})
        if not (isinstance(data, list) and data):
            raise RuntimeError("RoALT offline")
        snap = data[0].get("data", {})
        self.favourites = self._sorted_favourites(snap.get("favourites", []))
        self.accounts = snap.get("accounts", [])
        self.instances = snap.get("instances", [])
        self._reconcile_teams_from_snapshot(snap)
        self.root.after(0, lambda: (
            self._rebuild_teams_grid() if self.active_tab == 1 else None,
            self._refresh_badges_now() if self.badges_enabled else None,
            self._headless_wake_evt.set(),
        ))
        return f"Synced {len(self.favourites)} teams • {len(self.accounts)} accts"

    def _reconcile_teams_from_snapshot(self, snap: dict[str, Any]) -> bool:
        """Immediately reconcile favourites, renames, deleted accounts, and RoALT bulkProgress into songza_teams.json."""
        favs = self.favourites
        accts = self.accounts
        valid_aids = {int(a["id"]) for a in accts if a.get("id") is not None}
        team_map_dirty = False

        # 1. Preserve existing id -> name mappings into by_name BEFORE checking for recreated/deleted favourites
        for old_fid, old_name in list(self._fav_id_to_name.items()):
            if old_fid in self.team_accounts and self.team_accounts[old_fid]:
                nkey = self._norm_team_name(old_name)
                if self.team_accounts_by_name.get(nkey) != self.team_accounts[old_fid]:
                    self.team_accounts_by_name[nkey] = list(self.team_accounts[old_fid])
                    team_map_dirty = True

        # Build compact alias lookup from by_name (e.g. 'TEAM B 1' -> 'TEAMB1')
        compact_by_name: dict[str, list[int]] = {}
        for k, v in self.team_accounts_by_name.items():
            if v:
                ck = self._compact_team_key(k)
                if ck:
                    compact_by_name[ck] = list(v)

        # 2. Update id -> name map and auto-relink recreated/renamed/cross-PC favourites (by ID, name, or username!)
        uname_to_aid = {
            str(a.get("username", "")).strip().lower(): int(a["id"])
            for a in accts
            if a.get("id") is not None and a.get("username")
        }
        by_user_map = getattr(self, "team_accounts_by_username", {})
        compact_by_user = {self._compact_team_key(k): v for k, v in by_user_map.items() if v}
        valid_fids: set[str] = set()
        for f in favs:
            fid_s = str(f.get("id"))
            fname = str(f.get("name", "")).strip()
            valid_fids.add(fid_s)
            if fname:
                old_fname = self._fav_id_to_name.get(fid_s)
                self._fav_id_to_name[fid_s] = fname
                nkey = self._norm_team_name(fname)
                ckey = self._compact_team_key(fname)
                if old_fname and self._norm_team_name(old_fname) != nkey and self.team_accounts.get(fid_s):
                    self.team_accounts_by_name[nkey] = list(self.team_accounts[fid_s])
                    team_map_dirty = True
                if not self.team_accounts.get(fid_s):
                    # Try cross-PC username lookup first (safe when RoALT IDs differ on another PC!)
                    unames = by_user_map.get(nkey) or compact_by_user.get(ckey)
                    if unames:
                        resolved = [uname_to_aid[u.lower()] for u in unames if u.lower() in uname_to_aid]
                        if resolved:
                            self.team_accounts[fid_s] = resolved
                            self.team_accounts_by_name[nkey] = list(resolved)
                            team_map_dirty = True
                            self._log(f"↻ Synced team '{fname}' by username ({len(resolved)} accts)", "ok")
                if not self.team_accounts.get(fid_s):
                    matched = self.team_accounts_by_name.get(nkey) or compact_by_name.get(ckey)
                    if matched:
                        self.team_accounts[fid_s] = list(matched)
                        team_map_dirty = True
                        self._log(f"↻ Auto-synced team '{fname}' ({len(matched)} accounts) after RoALT change", "ok")
                else:
                    if self.team_accounts_by_name.get(nkey) != self.team_accounts[fid_s]:
                        self.team_accounts_by_name[nkey] = list(self.team_accounts[fid_s])
                        team_map_dirty = True

        # 3. Remove deleted favourites and prune deleted RoALT accountIds
        stale = [k for k in list(self.team_accounts.keys()) if k not in valid_fids]
        if stale:
            for k in stale:
                del self.team_accounts[k]
                self._fav_id_to_name.pop(k, None)
            team_map_dirty = True

        if valid_aids:
            for fid_s, aids in list(self.team_accounts.items()):
                pruned = [int(a) for a in aids if int(a) in valid_aids]
                if pruned != aids:
                    self.team_accounts[fid_s] = pruned
                    team_map_dirty = True

        # 4. Sync from RoALT bulkProgress (both SongzaALTS-initiated AND RoALT-GUI-initiated team launches!)
        bp = snap.get("bulkProgress") or {}
        items = bp.get("items") or []
        if items:
            learned = sorted({int(it["accountId"]) for it in items if it.get("accountId") is not None})
            bp_sig = (
                bp.get("favouriteId"),
                str(bp.get("label") or bp.get("name") or ""),
                tuple(learned),
                bool(bp.get("done", False)),
            )
            if learned:
                target_fid_s: Optional[str] = None
                if self._pending_learn_fav_id is not None and bp_sig[:3] != self._pending_learn_prev_bp[:3]:
                    target_fid_s = str(self._pending_learn_fav_id)
                    if bp.get("done", False):
                        self._pending_learn_fav_id = None
                elif bp_sig != self._last_bp_sync_sig:
                    # Also match launches started directly inside RoALT GUI if favouriteId/label/name is present
                    bp_fid = bp.get("favouriteId")
                    if bp_fid is not None and str(bp_fid) in valid_fids:
                        target_fid_s = str(bp_fid)
                    else:
                        bp_lbl = self._compact_team_key(bp.get("label") or bp.get("name") or "")
                        if bp_lbl:
                            for f in favs:
                                if self._compact_team_key(f.get("name", "")) == bp_lbl:
                                    target_fid_s = str(f.get("id"))
                                    break
                if target_fid_s and target_fid_s in valid_fids:
                    if self.team_accounts.get(target_fid_s) != learned:
                        self.team_accounts[target_fid_s] = learned
                        fname = self._fav_id_to_name.get(target_fid_s, f"#{target_fid_s}")
                        self.team_accounts_by_name[self._norm_team_name(fname)] = list(learned)
                        team_map_dirty = True
                        self._log(f"↻ Synced '{fname}' members from RoALT ({len(learned)} accts)", "ok")
                self._last_bp_sync_sig = bp_sig

        if team_map_dirty:
            self._save_team_map()
        self.selected_queue_fids = {fid for fid in self.selected_queue_fids if str(fid) in valid_fids}
        return team_map_dirty

    def _sorted_favourites(self, favs: Optional[list[dict]] = None) -> list[dict]:
        src = list(favs if favs is not None else (self.favourites or []))

        def sort_key(f: dict):
            raw = str(f.get("name", "")).strip()
            up = self._norm_team_name(raw)
            # Keep numbered TEAM 1..N first, then TEAM B 1..N, then other teams alphabetically
            is_plain_team = up.startswith("TEAM ") and len(up) > 5 and up[5].isdigit()
            is_other_team = up.startswith("TEAM ") and not is_plain_team
            group_rank = 0 if is_plain_team else (1 if is_other_team else 2)
            parts: list[tuple[int, Any]] = []
            buf = ""
            is_num = False
            for ch in up:
                if ch.isdigit() != is_num and buf:
                    parts.append((0, int(buf)) if is_num else (1, buf))
                    buf = ""
                is_num = ch.isdigit()
                buf += ch
            if buf:
                parts.append((0, int(buf)) if is_num else (1, buf))
            return (group_rank, parts, int(f.get("id", 0) or 0))

        return sorted(src, key=sort_key)

    def _load_team_map(self) -> dict[str, list[int]]:
        self.team_accounts_by_name = {}
        self.team_accounts_by_username: dict[str, list[str]] = {}
        try:
            if os.path.exists(TEAMS_MAP_FILE):
                with open(TEAMS_MAP_FILE, "r", encoding="utf-8") as f:
                    raw = json.load(f)
                if isinstance(raw, dict):
                    if "by_id" in raw or "by_name" in raw or "by_username" in raw:
                        by_id_raw = raw.get("by_id") or {}
                        by_name_raw = raw.get("by_name") or {}
                        by_user_raw = raw.get("by_username") or {}
                        if isinstance(by_name_raw, dict):
                            self.team_accounts_by_name = {
                                self._norm_team_name(k): [int(x) for x in v]
                                for k, v in by_name_raw.items()
                                if isinstance(v, list) and v
                            }
                        if isinstance(by_user_raw, dict):
                            self.team_accounts_by_username = {
                                self._norm_team_name(k): [str(x) for x in v if x]
                                for k, v in by_user_raw.items()
                                if isinstance(v, list) and v
                            }
                        if isinstance(by_id_raw, dict):
                            return {
                                str(k): [int(x) for x in v]
                                for k, v in by_id_raw.items()
                                if isinstance(v, list)
                            }
                    else:
                        return {str(k): [int(x) for x in v] for k, v in raw.items() if isinstance(v, list)}
        except Exception:
            pass
        return {}

    def _save_team_map(self) -> None:
        try:
            id_to_user = {
                int(a["id"]): str(a["username"])
                for a in (self.accounts or [])
                if a.get("id") is not None and a.get("username")
            }
            if not hasattr(self, "team_accounts_by_username"):
                self.team_accounts_by_username = {}
            # Always mirror known id -> name AND username mappings so moving PCs or recreating favourites never loses accounts!
            for fid_s, aids in self.team_accounts.items():
                if not aids:
                    continue
                fname = self._fav_id_to_name.get(str(fid_s))
                if fname:
                    nk = self._norm_team_name(fname)
                    self.team_accounts_by_name[nk] = list(aids)
                    unames = [id_to_user[int(a)] for a in aids if int(a) in id_to_user]
                    if unames:
                        self.team_accounts_by_username[nk] = unames
            payload = {
                "by_id": self.team_accounts,
                "by_name": self.team_accounts_by_name,
                "by_username": self.team_accounts_by_username,
            }
            with open(TEAMS_MAP_FILE, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
        except Exception:
            pass

    def _active_account_ids(self) -> set[int]:
        active: set[int] = set()
        for inst in self.instances:
            st = inst.get("state")
            if isinstance(st, dict):
                st = st.get("kind")
            if str(st).lower() in ("ingame", "starting", "joining"):
                aid = inst.get("accountId")
                if aid is not None:
                    active.add(int(aid))
        return active

    def _sync_queue_delay(self) -> int:
        raw = self.q_delay_var.get().strip()
        if raw.isdigit():
            self.queue_delay_val = max(0, min(999, int(raw)))
        else:
            self.q_delay_var.set(str(self.queue_delay_val))
        self._save_settings()
        return self.queue_delay_val * (60 if self.queue_delay_unit == "min" else 1)

    def _toggle_queue_unit(self) -> None:
        self.queue_delay_unit = "min" if self.queue_delay_unit == "sec" else "sec"
        self.q_unit_btn.set_text(self.queue_delay_unit)
        self._save_settings()

    def _clear_queue_selection(self) -> None:
        self.selected_queue_fids.clear()
        self._update_queue_button_label()
        if self.active_tab == 1:
            self._rebuild_teams_grid()

    def _toggle_team_checkbox(self, fid: int, checked: bool) -> None:
        if checked:
            self.selected_queue_fids.add(fid)
        else:
            self.selected_queue_fids.discard(fid)
        self._update_queue_button_label()

    def _update_queue_button_label(self) -> None:
        if self._queue_running:
            self.q_run_btn.set_text("■ Stop Queue", fill_idle="#C62828", fill_hover="#E53935", border_idle="#FF5252")
        else:
            cnt = len(self.selected_queue_fids)
            lbl = f"▶ Queue ({cnt})" if cnt else "▶ Run Queue"
            self.q_run_btn.set_text(lbl, fill_idle=self.IOS_BLUE, fill_hover="#3399FF", border_idle="#4DA6FF")

    def _toggle_team_queue(self) -> None:
        if self._queue_running:
            self._queue_cancel_evt.set()
            self._set_toast("Canceling queue…", self.IOS_AMBER)
            return

        ordered = [f for f in self.favourites if f.get("id") in self.selected_queue_fids]
        if not ordered:
            self._set_toast("Check teams first to queue!", self.IOS_AMBER)
            return

        delay_secs = self._sync_queue_delay()
        self._queue_running = True
        self._queue_cancel_evt.clear()
        self._update_queue_button_label()

        def worker():
            try:
                for idx, fav in enumerate(ordered):
                    if self._queue_cancel_evt.is_set():
                        self._set_toast("Queue canceled", self.MUTED)
                        return
                    fid = int(fav["id"])
                    fname = str(fav.get("name", f"Team #{fid}"))
                    self._set_toast(f"Queue {idx+1}/{len(ordered)}: Launching {fname}…", self.IOS_AMBER)

                    # Wait cleanly if RoALT already has an active batch running
                    while not self._queue_cancel_evt.is_set():
                        try:
                            st0 = self.mcp.call_tool("status", {})
                            bp0 = st0[0].get("data", {}).get("bulkProgress") if (isinstance(st0, list) and st0) else None
                            if bp0 and not bp0.get("done", True):
                                self._queue_cancel_evt.wait(3.5)
                                continue
                            self._act_launch_fav(fid, fname)
                            break
                        except Exception as exc:
                            if "already running" in str(exc).lower():
                                self._queue_cancel_evt.wait(4.0)
                                continue
                            self._set_toast(f"Skipped {fname}: {str(exc)[:18]}", self.IOS_ROSE)
                            break

                    # Wait until RoALT finishes this team's batch before counting down delay
                    for _ in range(90):
                        if self._queue_cancel_evt.is_set():
                            self._set_toast("Queue canceled", self.MUTED)
                            return
                        try:
                            st = self.mcp.call_tool("status", {})
                            bp = st[0].get("data", {}).get("bulkProgress") if (isinstance(st, list) and st) else None
                            if not bp or bp.get("done", True):
                                break
                        except Exception:
                            break
                        self._queue_cancel_evt.wait(2.0)

                    # Custom delay countdown before next team
                    if idx < len(ordered) - 1 and delay_secs > 0:
                        nxt_name = str(ordered[idx + 1].get("name", "next"))
                        for rem in range(delay_secs, 0, -1):
                            if self._queue_cancel_evt.is_set():
                                self._set_toast("Queue canceled", self.MUTED)
                                return
                            rem_txt = f"{rem//60}m {rem%60:02d}s" if rem >= 60 else f"{rem}s"
                            self._set_toast(f"Next: {nxt_name} in {rem_txt}…", self.IOS_SKY)
                            self._queue_cancel_evt.wait(1.0)

                self._set_toast(f"Queue done ({len(ordered)} teams)!", self.IOS_GREEN)
            finally:
                self._queue_running = False
                self.root.after(0, self._update_queue_button_label)

        threading.Thread(target=worker, daemon=True).start()

    def _rebuild_teams_grid(self) -> None:
        for child in self.teams_list_host.winfo_children():
            child.destroy()

        favs = self._sorted_favourites(self.favourites)
        self.teams_count_lbl.configure(text=f"{len(favs)} teams • Check to queue")

        if not favs:
            tk.Label(self.teams_list_host, text="No saved teams in RoALT", fg=self.MUTED, bg=self.BG, font=("Segoe UI", 8)).pack(anchor="w", pady=8)
            return

        active_ids = self._active_account_ids()
        max_h = min(224, max(86, len(favs) * 37 + 4))

        list_frame = tk.Frame(self.teams_list_host, bg=self.BG)
        list_frame.pack(fill="both", expand=True)

        canvas = tk.Canvas(list_frame, bg=self.BG, height=max_h, highlightthickness=0)
        vbar = SlimScrollbar(list_frame, command=canvas.yview, bg_color=self.BG, width=6)
        canvas.configure(yscrollcommand=vbar.set)
        if len(favs) > 6:
            vbar.pack(side="right", fill="y", padx=(3, 0))
        canvas.pack(side="left", fill="both", expand=True)

        inner = tk.Frame(canvas, bg=self.BG)
        win_id = canvas.create_window((0, 0), window=inner, anchor="nw")
        inner.bind("<Configure>", lambda _e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.bind("<Configure>", lambda e: canvas.itemconfigure(win_id, width=e.width))

        def on_wheel(e):
            self.tip.hide()
            canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")

        canvas.bind("<MouseWheel>", on_wheel)

        for fav in favs:
            fid = int(fav.get("id"))
            name = str(fav.get("name", f"Team #{fid}"))
            mapped = self.team_accounts.get(str(fid), [])
            running_cnt = sum(1 for a in mapped if a in active_ids) if mapped else 0

            row_wrap = tk.Frame(inner, bg=self.GLASS_BORDER, padx=1, pady=1)
            row_wrap.pack(fill="x", pady=2)
            row = tk.Frame(row_wrap, bg=self.GLASS, padx=7, pady=4)
            row.pack(fill="x")

            # Queue selection checkbox
            qvar = tk.BooleanVar(value=(fid in self.selected_queue_fids))
            qcb = tk.Checkbutton(
                row, variable=qvar, bg=self.GLASS, activebackground=self.GLASS,
                selectcolor="#0F1219", fg=self.IOS_SKY, activeforeground=self.IOS_SKY,
                bd=0, highlightthickness=0, padx=0, pady=0, cursor="hand2",
                command=lambda f_id=fid, v=qvar: self._toggle_team_checkbox(f_id, v.get()),
            )
            qcb.pack(side="left", padx=(0, 4))
            self.tip.attach(qcb, f"Check to include {name} in the launch queue.")

            has_drop = bool(mapped) and 0 < running_cnt < len(mapped)
            dot_col = self.IOS_AMBER if has_drop else (self.IOS_GREEN if running_cnt > 0 else "#475569")
            dot = tk.Label(row, text="●", fg=dot_col, bg=self.GLASS, font=("Segoe UI", 7))
            dot.pack(side="left", padx=(0, 4))

            badge = f" ({running_cnt}/{len(mapped)})" if mapped else ""
            disp_name = name if len(name) <= 15 else (name[:14] + "…")
            name_lbl = tk.Label(
                row, text=f"{disp_name}{badge}",
                fg=self.IOS_AMBER if has_drop else (self.TEXT if running_cnt > 0 else "#CBD5E1"),
                bg=self.GLASS, font=("Segoe UI Semibold", 8), anchor="w",
            )
            name_lbl.pack(side="left", fill="x", expand=True)

            b_hs = GlassHoldButton(
                row, text="Hold Stop",
                command=lambda fav_id=fid, fav_name=name: self._run_action(f"Stopping {fav_name}…", self._act_stop_team, fav_id, fav_name),
                hold_ms=1100, parent_bg=self.GLASS, width=60, height=22, radius=7, font_size=7,
                on_hold_change=lambda v: setattr(self, "_is_holding_btn", v),
            )
            b_hs.pack(side="right", padx=(3, 0))
            self.tip.attach(b_hs, f"Press & hold 1.1s to close ONLY {name}'s running accounts.")

            b_ed = GlassMiniButton(
                row, "✎", lambda fav_id=fid, fav_name=name: self._open_team_picker(fav_id, fav_name),
                parent_bg=self.GLASS, fill_idle="#222A3A", fill_hover="#2E384D",
                border_idle="#364259", text_color="#E2E8F0", width=24, height=22, radius=7, font_size=8,
            )
            b_ed.pack(side="right", padx=(3, 0))
            self.tip.attach(b_ed, f"Edit accounts assigned to {name}.")

            if has_drop:
                b_rc = GlassMiniButton(
                    row, "↻",
                    lambda fav_id=fid, fav_name=name: self._run_action(f"Reconnecting {fav_name}…", self._act_recon_team, fav_id, fav_name),
                    parent_bg=self.GLASS, fill_idle="#D97706", fill_hover="#F59E0B",
                    border_idle="#FBBF24", text_color="#FFFFFF", width=25, height=22, radius=7, font_size=9,
                )
                b_rc.pack(side="right")
                self.tip.attach(b_rc, f"Reconnect ONLY the dropped account(s) in {name}.")
            else:
                b_pl = GlassMiniButton(
                    row, "▶",
                    lambda fav_id=fid, fav_name=name: self._run_action(f"Launching {fav_name}…", self._act_launch_fav, fav_id, fav_name),
                    parent_bg=self.GLASS, fill_idle=self.IOS_BLUE, fill_hover="#3B82F6",
                    border_idle="#60A5FA", text_color="#FFFFFF", width=25, height=22, radius=7, font_size=8,
                )
                b_pl.pack(side="right")
                self.tip.attach(b_pl, f"Launch {name} using your saved FPS Limit.")

        bind_mousewheel_tree(inner, on_wheel)
        self._update_queue_button_label()
        if self.active_tab == 1:
            self.root.after(10, self._fit_height)

    def _open_team_picker(self, fav_id: int, fav_name: str) -> None:
        # Close any previously open team picker popup so windows don't stack
        prev_win = getattr(self, "_team_picker_win", None)
        if prev_win is not None:
            try:
                if prev_win.winfo_exists():
                    prev_win.destroy()
            except Exception:
                pass

        win = tk.Toplevel(self.root)
        self._team_picker_win = win
        win.overrideredirect(True)
        win.attributes("-topmost", True)
        win.attributes("-alpha", 0.96)
        win.configure(bg=self.OUTER_BORDER)

        pw, ph = 272, 410
        sw, sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
        rx, ry = self.root.winfo_x(), self.root.winfo_y()
        px = rx - pw - 10 if rx - pw - 10 >= 8 else min(sw - pw - 8, rx + self.root.winfo_width() + 10)
        py = max(10, min(ry, sh - ph - 10))
        win.geometry(f"{pw}x{ph}+{px}+{py}")
        win.after(30, lambda: apply_win11_glass(win))

        shell = tk.Frame(win, bg=self.BG, padx=10, pady=9)
        shell.pack(fill="both", expand=True, padx=1, pady=1)

        # 1. Header (Draggable) + Selected counter
        hdr = tk.Frame(shell, bg=self.BG, cursor="fleur")
        hdr.pack(side="top", fill="x", pady=(0, 6))
        hdr_left = tk.Frame(hdr, bg=self.BG, cursor="fleur")
        hdr_left.pack(side="left", fill="x", expand=True)
        title_l = tk.Label(hdr_left, text=f"{fav_name} Accounts", fg=self.TEXT, bg=self.BG, font=("Segoe UI Semibold", 9), anchor="w", cursor="fleur")
        title_l.pack(fill="x")
        count_l = tk.Label(hdr_left, text="0 / 0 selected", fg=self.IOS_SKY, bg=self.BG, font=("Segoe UI", 8), anchor="w", cursor="fleur")
        count_l.pack(fill="x")

        x_btn = self._hdr_btn(hdr, "×", win.destroy, hover_fg=self.IOS_ROSE)
        x_btn.pack(side="right", anchor="n")

        drag = {"x": 0, "y": 0}
        for w in (hdr, hdr_left, title_l, count_l):
            w.bind("<ButtonPress-1>", lambda e: drag.update(x=e.x_root - win.winfo_x(), y=e.y_root - win.winfo_y()))
            w.bind("<B1-Motion>", lambda e: win.geometry(f"+{e.x_root - drag['x']}+{e.y_root - drag['y']}"))

        # 2. Pack Bottom Save Button FIRST so expanding account list can NEVER push/cut it off!
        vars_map: dict[int, tk.BooleanVar] = {}
        initial_selected = set(int(x) for x in self.team_accounts.get(str(fav_id), []))

        def save_and_close():
            chosen = [aid for aid, v in vars_map.items() if v.get()]
            self.team_accounts[str(fav_id)] = chosen
            self._save_team_map()
            self._set_toast(f"Saved {len(chosen)} accts → {fav_name}", self.IOS_GREEN)
            if self.active_tab == 1:
                self._rebuild_teams_grid()
            if self.badges_enabled:
                self.root.after(40, self._refresh_badges_now)
            win.destroy()

        footer = tk.Frame(shell, bg=self.BG)
        footer.pack(side="bottom", fill="x", pady=(8, 0))
        GlassPillAction(
            footer, "✓", "Save Team", "", save_and_close,
            parent_bg=self.BG, fill_idle=self.IOS_BLUE, fill_hover="#3B82F6",
            border_idle="#60A5FA", border_hover="#93C5FD", accent="#FFFFFF", height=34,
        ).pack(fill="x")

        # 3. Search + All / Clear Toolbar
        tool_row = tk.Frame(shell, bg=self.BG)
        tool_row.pack(side="top", fill="x", pady=(0, 6))

        search_var = tk.StringVar()
        s_entry = tk.Entry(
            tool_row, textvariable=search_var, bg=self.GLASS, fg=self.TEXT,
            insertbackground=self.IOS_SKY, relief="flat", highlightthickness=1,
            highlightbackground=self.GLASS_BORDER, highlightcolor=self.IOS_SKY, font=("Segoe UI", 8),
        )
        s_entry.pack(side="left", fill="x", expand=True, ipady=3, padx=(0, 5))
        self.tip.attach(s_entry, "Type to filter accounts by username.")

        # 4. Scrollable Account List with SlimScrollbar + full recursive mousewheel support!
        list_wrap = tk.Frame(shell, bg=self.GLASS_BORDER, padx=1, pady=1)
        list_wrap.pack(side="top", fill="both", expand=True)
        list_box = tk.Frame(list_wrap, bg="#0B0E14", padx=3, pady=3)
        list_box.pack(fill="both", expand=True)

        list_canvas = tk.Canvas(list_box, bg="#0B0E14", highlightthickness=0)
        vbar = SlimScrollbar(list_box, command=list_canvas.yview, bg_color="#0B0E14", width=7)
        list_canvas.configure(yscrollcommand=vbar.set)
        vbar.pack(side="right", fill="y", padx=(3, 0))
        list_canvas.pack(side="left", fill="both", expand=True)

        inner = tk.Frame(list_canvas, bg="#0B0E14")
        wid = list_canvas.create_window((0, 0), window=inner, anchor="nw")
        inner.bind("<Configure>", lambda _e: list_canvas.configure(scrollregion=list_canvas.bbox("all")))
        list_canvas.bind("<Configure>", lambda e: list_canvas.itemconfigure(wid, width=e.width))

        def on_picker_wheel(e):
            if inner.winfo_reqheight() > list_canvas.winfo_height() + 2:
                list_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")
            return "break"

        list_canvas.bind("<MouseWheel>", on_picker_wheel)

        def update_counter():
            if not win.winfo_exists():
                return
            sel = sum(1 for v in vars_map.values() if v.get())
            tot = len(vars_map)
            count_l.configure(text=f"{sel} / {tot} accounts selected")

        def sync_vars_from_accounts(accts_list: list[dict]) -> None:
            for a in accts_list:
                if a.get("id") is None:
                    continue
                aid = int(a["id"])
                if aid not in vars_map:
                    vars_map[aid] = tk.BooleanVar(value=(aid in initial_selected))

        sync_vars_from_accounts(self.accounts)

        def set_filtered_selection(state: bool) -> None:
            q = search_var.get().strip().lower()
            for acc in self.accounts:
                if acc.get("id") is None:
                    continue
                aid = int(acc["id"])
                uname = str(acc.get("username", f"#{aid}"))
                disp = str(acc.get("displayName") or "")
                if q and (q not in uname.lower()) and (q not in disp.lower()):
                    continue
                if aid in vars_map:
                    vars_map[aid].set(state)
            render_list()

        b_clr = GlassMiniButton(
            tool_row, "Clear", lambda: set_filtered_selection(False),
            parent_bg=self.BG, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.MUTED, width=40, height=24, radius=7, font_size=7,
        )
        b_clr.pack(side="right")

        b_all = GlassMiniButton(
            tool_row, "All", lambda: set_filtered_selection(True),
            parent_bg=self.BG, fill_idle="#222A3A", fill_hover="#2E384D",
            border_idle="#364259", text_color=self.IOS_SKY, width=34, height=24, radius=7, font_size=7,
        )
        b_all.pack(side="right", padx=(0, 3))

        # Sort checked accounts at open time to top, then natural username sort (XayahEgg1, XayahEgg2, ..., XayahEgg12)
        pinned_top = set(initial_selected)

        def render_list(*_args):
            if not win.winfo_exists():
                return
            for ch in inner.winfo_children():
                ch.destroy()
            sync_vars_from_accounts(self.accounts)
            q = search_var.get().strip().lower()

            ordered_accts = sorted(
                [a for a in self.accounts if a.get("id") is not None],
                key=lambda a: (0 if int(a["id"]) in pinned_top else 1, natural_sort_key(a.get("username", ""))),
            )

            shown_rows = 0
            for acc in ordered_accts:
                aid = int(acc["id"])
                uname = str(acc.get("username", f"#{aid}"))
                disp = str(acc.get("displayName") or "")
                status = str(acc.get("status") or "valid").lower()
                if q and (q not in uname.lower()) and (q not in disp.lower()):
                    continue
                shown_rows += 1
                var = vars_map[aid]
                is_sel = bool(var.get())
                row_bg = "#172235" if is_sel else "#121722"

                rf = tk.Frame(inner, bg=row_bg, padx=6, pady=3, cursor="hand2")
                rf.pack(fill="x", pady=1)

                cb = tk.Checkbutton(
                    rf, variable=var, bg=row_bg, activebackground=row_bg,
                    selectcolor="#0B0E14", fg=self.IOS_SKY, activeforeground=self.IOS_SKY,
                    bd=0, highlightthickness=0, padx=0, pady=0, cursor="hand2",
                )
                cb.pack(side="left", padx=(0, 5))

                ul = tk.Label(
                    rf, text=uname, fg=self.TEXT if status == "valid" else self.IOS_AMBER,
                    bg=row_bg, font=("Segoe UI Semibold" if is_sel else "Segoe UI", 8), anchor="w", cursor="hand2",
                )
                ul.pack(side="left", fill="x", expand=True)

                tag_l = None
                if status != "valid":
                    tag_l = tk.Label(rf, text="LOCKED", fg=self.IOS_ROSE, bg="#2C161B", font=("Segoe UI Semibold", 6), padx=4, pady=0)
                    tag_l.pack(side="right")

                def _refresh_row_style(v=var, f=rf, c=cb, l=ul, st=status):
                    on = bool(v.get())
                    bg_c = "#172235" if on else "#121722"
                    f.configure(bg=bg_c)
                    c.configure(bg=bg_c, activebackground=bg_c)
                    l.configure(bg=bg_c, font=("Segoe UI Semibold" if on else "Segoe UI", 8))
                    update_counter()

                cb.configure(command=_refresh_row_style)

                def _toggle_row(_e=None, v=var, fn=_refresh_row_style):
                    v.set(not v.get())
                    fn()

                for w in (rf, ul) + ((tag_l,) if tag_l else ()):
                    w.bind("<Button-1>", _toggle_row)
                for w in (rf, cb, ul) + ((tag_l,) if tag_l else ()):
                    w.bind("<Enter>", lambda _e, f=rf, c=cb, l=ul: (f.configure(bg="#1E293B"), c.configure(bg="#1E293B"), l.configure(bg="#1E293B")))
                    w.bind("<Leave>", lambda _e, fn=_refresh_row_style: fn())

            if shown_rows == 0:
                msg = "No matching accounts" if self.accounts else "Loading accounts from RoALT…"
                tk.Label(inner, text=msg, fg=self.MUTED, bg="#0B0E14", font=("Segoe UI", 8), pady=14).pack(fill="x")

            bind_mousewheel_tree(inner, on_picker_wheel)
            inner.update_idletasks()
            list_canvas.configure(scrollregion=list_canvas.bbox("all"))
            update_counter()

        search_var.trace_add("write", render_list)
        render_list()

        # Live background sync from RoALT so newly added accounts always appear immediately!
        def _fetch_fresh_accounts():
            try:
                data = self.mcp.call_tool("status", {})
                if isinstance(data, list) and data:
                    fresh = data[0].get("data", {}).get("accounts", [])
                    if isinstance(fresh, list) and fresh:
                        self.accounts = fresh
                        self.root.after(0, render_list)
            except Exception:
                pass

        threading.Thread(target=_fetch_fresh_accounts, daemon=True).start()

    # ==================== TUNING & MCP ACTIONS ====================

    def _read_current_fps(self) -> int:
        try:
            if os.path.exists(ROBLOX_SETTINGS_XML):
                with open(ROBLOX_SETTINGS_XML, "r", encoding="utf-8", errors="ignore") as f:
                    m = re.search(r'<int name="FramerateCap">(\d+)</int>', f.read())
                    if m:
                        return int(m.group(1))
        except Exception:
            pass
        return 10

    def _apply_profile(self, fps: int, cpu_cap: Optional[int]) -> None:
        self.fps_var.set(str(fps))
        self.cpu_var.set("Off" if cpu_cap is None else str(cpu_cap))
        self._run_action(
            f"Applying {fps} FPS + {'No Cap' if cpu_cap is None else f'{cpu_cap}%'}…",
            self._act_apply_profile, fps, cpu_cap,
        )

    def _act_apply_profile(self, fps: int, cpu_cap: Optional[int]) -> str:
        self._act_set_fps(fps)
        return self._act_live_cpu_cap(cpu_cap)

    def _unfocus_entries_on_bg_click(self, event) -> None:
        if not isinstance(event.widget, tk.Entry):
            try:
                if isinstance(self.root.focus_get(), tk.Entry):
                    self.shell.focus_set()
            except Exception:
                pass

    def _setup_smart_entry(self, entry: tk.Entry, on_commit: Callable[[], None], on_cancel: Callable[[], None]) -> None:
        entry.bind("<FocusIn>", lambda _e: entry.after(1, lambda: (entry.select_range(0, "end"), entry.icursor("end"))))
        entry.bind("<Return>", lambda _e: (self.shell.focus_set(), on_commit()))
        entry.bind("<Escape>", lambda _e: (on_cancel(), self.shell.focus_set()))
        entry.bind("<FocusOut>", lambda _e: on_commit())

    def _step_fps(self, direction: int) -> None:
        raw = self.fps_var.get().strip().lower()
        if raw.isdigit():
            cur = int(raw)
        elif raw in ("", "off", "none"):
            cur = 0
        else:
            cur = self.custom_fps
        if direction > 0 and cur == 0:
            nxt = 5
        elif direction < 0 and cur <= 5:
            nxt = 0
        else:
            step = 1 if (cur < 15 or (cur == 15 and direction < 0)) else 5
            nxt = clamp_roalt_fps(cur + direction * step)
        self.fps_var.set(str(nxt))
        if self._fps_debounce_id:
            try:
                self.root.after_cancel(self._fps_debounce_id)
            except Exception:
                pass
        self._fps_debounce_id = self.root.after(450, lambda: self._apply_fps_from_entry(force=True))

    def _step_cpu(self, direction: int) -> None:
        raw = self.cpu_var.get().strip().lower()
        if raw.isdigit():
            cur = int(raw)
        elif raw in ("", "off", "none"):
            cur = 0
        else:
            cur = 0 if self.custom_cpu_cap is None else self.custom_cpu_cap
        nxt = max(0, min(100, cur + direction))
        self.cpu_var.set("Off" if nxt == 0 else str(nxt))
        if self._cpu_debounce_id:
            try:
                self.root.after_cancel(self._cpu_debounce_id)
            except Exception:
                pass
        self._cpu_debounce_id = self.root.after(500, lambda: self._apply_cpu_from_entry(force=True))

    def _apply_fps_from_entry(self, force: bool = True) -> None:
        self._fps_debounce_id = None
        raw = self.fps_var.get().strip().lower()
        if raw in ("", "off", "none"):
            val = 0
        elif raw.isdigit():
            val = clamp_roalt_fps(int(raw))
        else:
            self.fps_var.set(str(self.custom_fps))
            self._set_toast("FPS must be 5–360 (0=Off)", self.IOS_ROSE)
            return
        self.fps_var.set(str(val))
        if not force and val == self.custom_fps:
            return
        self._run_action(f"Setting FPS to {val}…", self._act_set_fps, val)

    def _apply_cpu_from_entry(self, force: bool = True) -> None:
        self._cpu_debounce_id = None
        raw = self.cpu_var.get().strip().lower()
        if raw in ("", "off", "none", "0"):
            self.cpu_var.set("Off")
            if not force and self.custom_cpu_cap is None:
                return
            self._run_action("Removing CPU cap…", self._act_live_cpu_cap, None)
            return
        if not raw.isdigit():
            self.cpu_var.set("Off" if self.custom_cpu_cap is None else str(self.custom_cpu_cap))
            self._set_toast("CPU% must be 1–100 or Off", self.IOS_ROSE)
            return
        val = max(1, min(100, int(raw)))
        self.cpu_var.set(str(val))
        if not force and val == self.custom_cpu_cap:
            return
        self._run_action(f"Applying {val}% CPU live…", self._act_live_cpu_cap, val)

    def _act_set_fps(self, fps: int) -> str:
        fps = clamp_roalt_fps(fps)
        self.custom_fps = fps
        self.root.after(0, self._save_settings)
        updated_xml = False
        if os.path.exists(ROBLOX_SETTINGS_XML):
            with open(ROBLOX_SETTINGS_XML, "r", encoding="utf-8", errors="ignore") as f:
                content = f.read()
            if '<int name="FramerateCap">' in content:
                new_content = re.sub(r'<int name="FramerateCap">\d+</int>', f'<int name="FramerateCap">{fps}</int>', content)
                with open(ROBLOX_SETTINGS_XML, "w", encoding="utf-8") as f:
                    f.write(new_content)
                updated_xml = True
        label = "Uncapped FPS" if fps == 0 else f"{fps} FPS"
        return f"{label} saved (next launch)" if updated_xml else f"{label} set"

    def _act_live_cpu_cap(self, cap: Optional[int]) -> str:
        self.custom_cpu_cap = cap
        self.root.after(0, self._save_settings)
        eco = cap is not None
        ok, _ = self._for_each_ingame(
            "set_limits",
            lambda iid: {"id": iid, "limits": {"cpuCap": cap, "eco": eco, "trimEveryMin": 10}},
        )
        if cap is None:
            return f"Full CPU ({ok} inGame)"
        return f"Live CPU {cap}% + Eco ({ok} inGame)"

    def _for_each_ingame(self, tool_name: str, make_args: Callable[[str], dict]) -> tuple[int, int]:
        insts = self._get_ingame_instances()
        ok, skipped = 0, 0
        for inst in insts:
            iid = inst.get("id") or inst.get("instanceId")
            if not iid:
                continue
            try:
                self.mcp.call_tool(tool_name, make_args(iid))
                ok += 1
            except Exception:
                skipped += 1
        return ok, skipped

    # ==================== WINDOW COLLECTION, TILING & BADGES ====================

    def _collect_roblox_windows_detailed(self) -> list[tuple[int, int, str]]:
        """Fast pure-Win32 Roblox client window enumeration (no tasklist subprocess spike — ~2ms even at 70+ alts)."""
        u32 = ctypes.windll.user32
        k32 = ctypes.windll.kernel32
        k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
        k32.OpenProcess.restype = wt.HANDLE
        k32.QueryFullProcessImageNameW.argtypes = [wt.HANDLE, wt.DWORD, wt.LPWSTR, ctypes.POINTER(wt.DWORD)]
        k32.QueryFullProcessImageNameW.restype = wt.BOOL
        k32.CloseHandle.argtypes = [wt.HANDLE]
        k32.CloseHandle.restype = wt.BOOL

        pid_is_roblox: dict[int, bool] = {}
        found_by_pid: dict[int, tuple[int, str, bool]] = {}
        WNDENUMPROC = ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
        name_buf = ctypes.create_unicode_buffer(260)

        def is_roblox_pid(p: int) -> bool:
            cached = pid_is_roblox.get(p)
            if cached is not None:
                return cached
            res = False
            h = k32.OpenProcess(0x1000, False, p)  # PROCESS_QUERY_LIMITED_INFORMATION
            if h:
                try:
                    sz = wt.DWORD(260)
                    if k32.QueryFullProcessImageNameW(h, 0, name_buf, ctypes.byref(sz)):
                        res = os.path.basename(name_buf.value).lower() == "robloxplayerbeta.exe"
                finally:
                    k32.CloseHandle(h)
            pid_is_roblox[p] = res
            return res

        def cb(hwnd, _lp):
            cls = ctypes.create_unicode_buffer(64)
            u32.GetClassNameW(hwnd, cls, 64)
            cls_v = cls.value
            if cls_v in ("IME", "MSCTFIME UI", "tooltips_class32", "SystrayIcon"):
                return True
            tlen = u32.GetWindowTextLengthW(hwnd)
            if cls_v != "WINDOWSCLIENT" and tlen == 0:
                return True
            pid = ctypes.c_ulong(0)
            u32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            p = int(pid.value)
            if not p or not is_roblox_pid(p):
                return True
            buf = ctypes.create_unicode_buffer(max(1, tlen + 1))
            u32.GetWindowTextW(hwnd, buf, tlen + 1)
            is_client = (cls_v == "WINDOWSCLIENT")
            prev = found_by_pid.get(p)
            if prev is None or (is_client and not prev[2]):
                found_by_pid[p] = (int(hwnd), buf.value, is_client)
            return True

        try:
            u32.EnumWindows(WNDENUMPROC(cb), 0)
        except Exception:
            return []
        return [(hwnd, pid, title) for pid, (hwnd, title, _) in found_by_pid.items()]

    def _collect_roblox_windows(self) -> list[tuple[int, str]]:
        return [(hwnd, title) for hwnd, _pid, title in self._collect_roblox_windows_detailed()]

    def _resolve_window_label(self, hwnd: int, pid: int, title: str) -> str:
        """Resolve a human-readable account label for any Roblox client (works with or without RoALT)."""
        id_to_uname = {
            int(a["id"]): str(a["username"])
            for a in self.accounts
            if a.get("id") is not None and a.get("username")
        }
        for inst in self.instances:
            inst_pid = inst.get("pid") or (inst.get("launch") or {}).get("pid")
            if inst_pid is not None and int(inst_pid) == int(pid):
                aid = inst.get("accountId")
                if aid is not None and int(aid) in id_to_uname:
                    return id_to_uname[int(aid)]

        clean = (title or "").strip()
        if clean:
            token = re.split(r"[\s·\-–—]+", clean)[0]
            if token and token.lower() != "roblox":
                for u in id_to_uname.values():
                    if u.lower() == token.lower():
                        return u
                return token[:24]
            if clean.lower() != "roblox":
                return clean[:24]
        return f"Roblox (PID {pid})"

    # ==================== HEADLESS MANAGER ENGINE ====================

    def _headless_target_cpu_cap(self) -> Optional[int]:
        """Dynamic Ultra OS CPU cap targeting ~30% total CPU while keeping Lua scripts/Auto-Summon ticking smoothly."""
        if self.headless_mode in ("fast", "turbo"):
            return None
        n = max(1, len(self._headless_hwnds), len(self.instances))
        # Floor at 4% so client Lua Heartbeat/Auto-Summon never stalls; ~6% each at 26 alts -> ~30% total CPU
        return max(4, min(10, int(round(156.0 / n))))

    def _apply_headless_perf_for_mode(self, pid: int) -> None:
        """Ultra: 260x220 awake cloak + EcoQoS (BELOW_NORMAL) + RAM trim (no Job Hard Cap deadlock -> ~0.5% CPU, -88% vs visible).
        Fast: 260x220 awake cloak + BELOW_NORMAL (no EcoQoS, faster scripts) + RAM trim.
        Turbo: 320x240 awake cloak + NORMAL priority (100% uncapped)."""
        if not pid:
            return
        # Never apply Win32 Job Object Hard Cap in awake cloak (proven to deadlock Roblox Lua threads to 0.0% CPU!)
        self._headless_limiter.set_cap(pid, None)
        if self.headless_mode == "ultra":
            _set_process_headless_perf(pid, enable=True, trim_ram=False, below_normal=True)
        elif self.headless_mode == "fast":
            _set_process_headless_perf(pid, enable=False, trim_ram=False)
            try:
                k32 = ctypes.windll.kernel32
                h = k32.OpenProcess(0x0200, False, int(pid))
                if h:
                    k32.SetPriorityClass(h, 0x00004000)  # BELOW_NORMAL without EcoQoS
                    k32.CloseHandle(h)
            except Exception:
                pass
        else:
            _set_process_headless_perf(pid, enable=False, trim_ram=False)

    def _headless_mode_tag(self) -> str:
        if self.headless_mode == "turbo":
            return "Turbo"
        if self.headless_mode == "fast":
            return "Fast"
        return "Ultra"

    def _update_headless_mode_btns(self) -> None:
        btns = getattr(self, "_hl_mode_btns", None)
        if not btns:
            return
        styles = {
            "ultra": ("Ultra", self.IOS_BLUE, "#3B82F6", "#60A5FA"),
            "fast": ("Fast", "#15803D", "#16A34A", "#22C55E"),
            "turbo": ("Turbo", "#B45309", "#D97706", "#F59E0B"),
        }
        hints = {
            "ultra": "Ultra: Low CPU/RAM (260×220 awake cloak — scripts keep running)",
            "fast": "Fast: No CPU cap + 260×220 awake cloak + RAM trim",
            "turbo": "Turbo: 100% uncapped speed while hidden (no limits)",
        }
        for mkey, btn in btns.items():
            lbl, fi, fh, bi = styles[mkey]
            if mkey == self.headless_mode:
                btn.set_text(lbl, fill_idle=fi, fill_hover=fh, border_idle=bi, text_color="#FFFFFF")
            else:
                btn.set_text(lbl, fill_idle="#222A3A", fill_hover="#2E384D", border_idle="#364259", text_color=self.MUTED)
        hint_lbl = getattr(self, "headless_mode_hint", None)
        if hint_lbl:
            hint_lbl.configure(text=hints.get(self.headless_mode, ""))

    def _sync_roalt_limits_for_headless_mode(self) -> None:
        """Prevent RoALT's CPU cap from double-capping or freezing scripts while clients are hidden in Headless."""
        try:
            has_hl = bool(self.headless_enabled or self._headless_hwnds)
            if has_hl:
                use_eco = (self.headless_mode == "ultra")
                self._for_each_ingame(
                    "set_limits",
                    lambda iid: {"id": iid, "limits": {"cpuCap": None, "eco": use_eco, "trimEveryMin": 10}},
                )
            elif self.custom_cpu_cap is not None:
                cap = self.custom_cpu_cap
                self._for_each_ingame(
                    "set_limits",
                    lambda iid: {"id": iid, "limits": {"cpuCap": cap, "eco": True, "trimEveryMin": 10}},
                )
        except Exception:
            pass

    def _act_set_headless_mode(self, mode: str) -> str:
        if mode not in ("ultra", "fast", "turbo"):
            mode = "ultra"
        self.headless_mode = mode
        self._save_settings()
        self.root.after(0, self._update_headless_mode_btns)

        wins = self._collect_roblox_windows_detailed()
        hidden_items = [
            (h, p) for h, p, _t in wins
            if (h in self._headless_hwnds) or (not ctypes.windll.user32.IsWindowVisible(h))
        ]
        if hidden_items:
            self._batch_hide_headless(hidden_items)
        self._sync_roalt_limits_for_headless_mode()
        self._headless_wake_evt.set()
        return f"Headless mode: {self._headless_mode_tag()} ({len(hidden_items)} hidden)"

    def _schedule_staggered_ram_trim(self, pids: list[int], initial_delay: float = 1.6) -> None:
        """Defer & stagger Working Set trims (35ms/PID) so hiding 26-70 clients never causes a page-fault CPU spike."""
        uniq = [int(p) for p in dict.fromkeys(pids) if p and p > 0]
        if not uniq:
            return

        def worker():
            if self._headless_scan_stop_evt.wait(initial_delay):
                return
            for p in uniq:
                if self._headless_scan_stop_evt.is_set():
                    break
                _trim_process_ram(p)
                if self._headless_scan_stop_evt.wait(0.035):
                    break

        threading.Thread(target=worker, daemon=True).start()

    def _batch_hide_headless(self, items: list[tuple[int, int]]) -> int:
        """Micro Off-Screen Awake Cloak (ALL 3 modes):
        Keeps WS_VISIBLE=1 off-screen + WS_EX_TOOLWINDOW (invisible on screen & taskbar) and shrinks to 160x120
        (240x180 in Turbo) so GPU/CPU rendering drops ~85-90% while Lua scripts / Heartbeat / Auto-Summon NEVER freeze!"""
        u32 = ctypes.windll.user32
        if not items:
            return 0

        class RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

        GWL_EXSTYLE = -20
        WS_EX_TOOLWINDOW = 0x00000080
        WS_EX_APPWINDOW = 0x00040000
        now_m = time.monotonic()
        vx = u32.GetSystemMetrics(76)
        vw = u32.GetSystemMetrics(78) or u32.GetSystemMetrics(0)
        off_x = vx + vw + 120
        # 260x220 stays safely above Roblox's 256x219 MINTRACKSIZE (zero swapchain stretch glitch!) while cutting GPU load ~95%
        cloak_w, cloak_h = (320, 240) if self.headless_mode == "turbo" else (260, 220)
        valid: list[tuple[int, int]] = []
        with self._headless_pulse_lock:
            for idx, (hwnd, pid) in enumerate(items):
                if not u32.IsWindow(hwnd):
                    continue
                if (
                    hwnd not in self._headless_cloaked
                    and u32.IsWindowVisible(hwnd)
                    and not u32.IsIconic(hwnd)
                    and not u32.IsZoomed(hwnd)
                ):
                    rc = RECT()
                    if u32.GetWindowRect(hwnd, ctypes.byref(rc)):
                        w, h = rc.right - rc.left, rc.bottom - rc.top
                        if w >= 100 and h >= 80 and rc.left < vx + vw:
                            self._headless_saved_rects[hwnd] = (rc.left, rc.top, w, h)
                self._apply_headless_perf_for_mode(pid)
                oy = 40 + (idx % 8) * 16
                if hwnd not in self._headless_saved_exstyle:
                    self._headless_saved_exstyle[hwnd] = int(u32.GetWindowLongW(hwnd, GWL_EXSTYLE))
                ex = self._headless_saved_exstyle[hwnd]
                new_ex = (ex | WS_EX_TOOLWINDOW) & ~WS_EX_APPWINDOW
                # Brief SW_HIDE -> SetWindowLongW -> SW_SHOWNOACTIVATE off-screen hides taskbar button while keeping WS_VISIBLE=1!
                u32.ShowWindow(hwnd, 0)
                u32.SetWindowLongW(hwnd, GWL_EXSTYLE, new_ex)
                _set_window_normal_rect(hwnd, off_x, oy, cloak_w, cloak_h, preserve_show=False)
                u32.ShowWindow(hwnd, 4)  # SW_SHOWNOACTIVATE (awake, un-minimized, zero focus steal!)
                u32.SetWindowPos(hwnd, 0, off_x, oy, cloak_w, cloak_h, 0x0004 | 0x0010 | 0x0400 | 0x4000)
                self._headless_cloaked.add(hwnd)
                valid.append((hwnd, pid))

            if not valid:
                return 0

            for hwnd, _pid in valid:
                if u32.IsWindow(hwnd):
                    self._headless_hwnds.add(hwnd)
                    self._headless_manual_shown.discard(hwnd)
                    self._headless_last_wake_ts.setdefault(hwnd, now_m)
                    self._headless_last_trim_ts[hwnd] = now_m
                    existing_b = self._badge_windows.get(hwnd)
                    if existing_b:
                        self.root.after(0, lambda bw=existing_b[0]: bw.withdraw() if bw.winfo_exists() else None)

        # Only run staggered RAM trim in Ultra/Fast (skip in Turbo so zero page-fault stutter during banner pulls)
        if self.headless_mode != "turbo":
            self._schedule_staggered_ram_trim([p for _h, p in valid], initial_delay=1.6)
        return len(valid)

    def _restore_exstyle_if_cloaked(self, hwnd: int) -> None:
        u32 = ctypes.windll.user32
        self._headless_cloaked.discard(hwnd)
        orig_ex = self._headless_saved_exstyle.pop(hwnd, None)
        if orig_ex is not None and u32.IsWindow(hwnd):
            try:
                u32.ShowWindow(hwnd, 0)
                u32.SetWindowLongW(hwnd, -20, orig_ex)
            except Exception:
                pass

    def _batch_show_headless(self, items: list[tuple[int, int]], manual: bool = False, will_tile: bool = True) -> int:
        """Instant parallel show: ALWAYS lifts Ultra hard CPU cap & EcoQoS so visible windows never freeze or disconnect."""
        u32 = ctypes.windll.user32
        if not items:
            return 0
        valid: list[tuple[int, int]] = []
        # Update shared state under lock briefly, then do Win32 calls without holding pulse lock
        with self._headless_pulse_lock:
            for hwnd, pid in items:
                if not u32.IsWindow(hwnd):
                    continue
                self._headless_hwnds.discard(hwnd)
                if manual:
                    self._headless_manual_shown.add(hwnd)
                else:
                    self._headless_manual_shown.discard(hwnd)
                valid.append((hwnd, pid))

        if not valid:
            return 0

        # Phase 1 & 2: Smooth wave wake (4 clients/wave, 55ms gap) so GPU swapchains & trimmed RAM
        # page back in smoothly without freezing the mouse/desktop when unhiding 24-70 Ultra clients!
        wave_size = 4 if len(valid) > 6 else len(valid)
        for i in range(0, len(valid), wave_size):
            chunk = valid[i : i + wave_size]
            for hwnd, pid in chunk:
                if not u32.IsWindow(hwnd):
                    continue
                if pid:
                    self._headless_limiter.set_cap(pid, None)
                    _set_process_headless_perf(pid, enable=False, trim_ram=False)
                was_cloaked = hwnd in self._headless_cloaked
                self._restore_exstyle_if_cloaked(hwnd)
                saved = self._headless_saved_rects.pop(hwnd, None)
                if saved and (not will_tile or was_cloaked):
                    _set_window_normal_rect(hwnd, saved[0], saved[1], saved[2], saved[3], preserve_show=False)
                # SW_SHOWNOACTIVATE avoids stealing focus mid-wave; SW_RESTORE if minimized
                u32.ShowWindowAsync(hwnd, 9 if u32.IsIconic(hwnd) else 4)
                if saved and (not will_tile or was_cloaked):
                    sx, sy, cw, ch = saved
                    u32.SetWindowPos(hwnd, 0, sx, sy, cw, ch, 0x0004 | 0x0010 | 0x4000)
            if i + wave_size < len(valid):
                time.sleep(0.055)
        return len(valid)

    def _set_hwnd_headless(self, hwnd: int, pid: int, hide: bool, manual: bool = False) -> bool:
        """Hide/show a single Roblox window cleanly with zero CPU spike + Win11 Efficiency Mode & Job CPU cap."""
        u32 = ctypes.windll.user32
        if not u32.IsWindow(hwnd):
            return False

        if hide:
            return self._batch_hide_headless([(hwnd, pid)]) > 0

        with self._headless_pulse_lock:
            self._headless_hwnds.discard(hwnd)
            self._restore_exstyle_if_cloaked(hwnd)
            if manual:
                self._headless_manual_shown.add(hwnd)
                # Unpin from micro-grid layout guard so manually viewing a single client never snaps/shrinks it back
                self._last_tile_layout.pop(hwnd, None)
            else:
                self._headless_manual_shown.discard(hwnd)
            if pid:
                self._headless_limiter.set_cap(pid, None)
                if self.custom_cpu_cap is None:
                    _set_process_headless_perf(pid, enable=False, trim_ram=False)
            saved = self._headless_saved_rects.pop(hwnd, None) or self._last_tile_layout.get(hwnd)
            # If user manually views a single client that was saved at a tiny micro-grid size, open it at a comfortable viewable size
            if manual and (not saved or saved[2] < 480 or saved[3] < 360):
                sw = u32.GetSystemMetrics(0) or 1920
                sh = u32.GetSystemMetrics(1) or 1080
                vw, vh = min(900, max(640, sw // 2)), min(640, max(460, int(sh * 0.58)))
                vx, vy = max(40, (sw - vw) // 2), max(40, (sh - vh) // 2)
                saved = (vx, vy, vw, vh)
            if saved:
                sx, sy, cw, ch = saved
                _set_window_normal_rect(hwnd, sx, sy, cw, ch, preserve_show=False)
            u32.ShowWindow(hwnd, 9)  # SW_RESTORE (ensures un-minimized + visible!)
            if saved:
                sx, sy, cw, ch = saved
                u32.SetWindowPos(hwnd, 0, sx, sy, cw, ch, 0x0004 | 0x0010 | 0x0400)
            if manual:
                try:
                    u32.BringWindowToTop(hwnd)
                    u32.SetForegroundWindow(hwnd)
                except Exception:
                    pass
            return True

    def _sync_headless_toggles_ui(self) -> None:
        on = self.headless_enabled
        if getattr(self, "headless_toggle_ctrl", None):
            self.headless_toggle_ctrl.set_state(on)
        if getattr(self, "headless_toggle_tuning", None):
            self.headless_toggle_tuning.set_state(on)

    def _act_toggle_headless(self) -> str:
        if not self.headless_enabled:
            self.headless_enabled = True
            self._save_settings()
            self.root.after(0, self._sync_headless_toggles_ui)
            return self._act_headless_hide_all()
        return self._act_headless_show_all()

    def _act_headless_hide_all(self) -> str:
        # Manual Hide All: hides open windows WITHOUT forcing Auto-Hide toggle ON
        self._micro_grid_active = False
        self._headless_manual_shown.clear()
        wins = self._collect_roblox_windows_detailed()
        hidden = self._batch_hide_headless([(h, p) for h, p, _t in wins])
        self._sync_roalt_limits_for_headless_mode()
        self._headless_wake_evt.set()
        return f"Hidden {hidden}/{len(wins)} ({self._headless_mode_tag()})"

    def _act_headless_show_all(self) -> str:
        # Turn Auto-Hide OFF immediately so background scanner can never re-hide shown windows
        self.headless_enabled = False
        self._save_settings()
        self.root.after(0, self._sync_headless_toggles_ui)
        self._headless_manual_shown.clear()
        wins = self._collect_roblox_windows_detailed()
        shown = self._batch_show_headless([(h, p) for h, p, _t in wins], manual=False, will_tile=True)
        self._headless_wake_evt.set()
        if shown > 0:
            time.sleep(0.35)
            try:
                self._act_tile(True)
            except Exception:
                pass
        if self.badges_enabled:
            self.root.after(80, self._refresh_badges_now)
        return f"Shown & restored {shown}/{len(wins)}"

    def _act_toggle_single_headless(self, hwnd: int, pid: int, label: str) -> str:
        u32 = ctypes.windll.user32
        if not u32.IsWindow(hwnd):
            self._headless_wake_evt.set()
            return f"{label} closed"
        currently_hidden = (hwnd in self._headless_hwnds) or (not u32.IsWindowVisible(hwnd))
        if currently_hidden:
            self._set_hwnd_headless(hwnd, pid, hide=False, manual=True)
            self._headless_wake_evt.set()
            if self.badges_enabled:
                self.root.after(80, self._refresh_badges_now)
            return f"Shown {label}"
        else:
            self._set_hwnd_headless(hwnd, pid, hide=True, manual=False)
            self._headless_wake_evt.set()
            return f"Hidden {label} (Eco+RAM trim)"

    def _step_headless_interval(self, direction: int) -> None:
        raw = self.hl_interval_var.get().strip()
        cur = int(raw) if raw.isdigit() else self.headless_scan_interval
        step = 1 if (cur < 10 or (cur == 10 and direction < 0)) else 5
        nxt = clamp_headless_interval(cur + direction * step)
        self.hl_interval_var.set(str(nxt))
        if self._headless_interval_debounce_id:
            try:
                self.root.after_cancel(self._headless_interval_debounce_id)
            except Exception:
                pass
        self._headless_interval_debounce_id = self.root.after(400, lambda: self._apply_headless_interval_from_entry(force=True))

    def _apply_headless_interval_from_entry(self, force: bool = True) -> None:
        self._headless_interval_debounce_id = None
        raw = self.hl_interval_var.get().strip()
        if not raw.isdigit():
            self.hl_interval_var.set(str(self.headless_scan_interval))
            self._set_toast("Scan interval: 2–120s", self.IOS_ROSE)
            return
        val = clamp_headless_interval(int(raw))
        self.hl_interval_var.set(str(val))
        if not force and val == self.headless_scan_interval:
            return
        self.headless_scan_interval = val
        self._save_settings()
        self._headless_wake_evt.set()
        self._set_toast(f"Headless scan: {val}s", self.IOS_SKY)

    def _start_headless_scanner_thread(self) -> None:
        def loop():
            u32 = ctypes.windll.user32
            while not self._headless_scan_stop_evt.is_set():
                try:
                    wins = self._collect_roblox_windows_detailed()
                    live_hwnds = {h for h, _p, _t in wins}
                    live_pids = {p for _h, p, _t in wins if p}
                    self._headless_limiter.prune(live_pids)

                    # Prune closed windows from tracking sets
                    for stale in list(self._headless_hwnds - live_hwnds):
                        self._headless_hwnds.discard(stale)
                    for stale in list(self._headless_cloaked - live_hwnds):
                        self._headless_cloaked.discard(stale)
                        self._headless_saved_exstyle.pop(stale, None)
                    for stale in list(self._headless_manual_shown - live_hwnds):
                        self._headless_manual_shown.discard(stale)
                    for stale in list(self._headless_saved_rects.keys()):
                        if stale not in live_hwnds:
                            self._headless_saved_rects.pop(stale, None)
                            self._headless_last_wake_ts.pop(stale, None)
                            self._headless_last_trim_ts.pop(stale, None)
                    for stale in list(self._headless_first_seen_ts.keys()):
                        if stale not in live_hwnds:
                            self._headless_first_seen_ts.pop(stale, None)

                    now_m = time.monotonic()
                    to_hide_batch: list[tuple[int, int]] = []
                    to_trim_pids: list[int] = []
                    for hwnd, pid, _title in wins:
                        first_ts = self._headless_first_seen_ts.setdefault(hwnd, now_m)
                        is_vis = bool(u32.IsWindowVisible(hwnd))
                        is_cloaked = hwnd in self._headless_cloaked
                        if self.headless_enabled and hwnd != self._pulsing_hwnd and hwnd not in self._headless_manual_shown:
                            if is_vis and not is_cloaked:
                                # Re-hide immediately if previously hidden (e.g. RoALT popped it); 8s grace for brand-new clients
                                if hwnd in self._headless_hwnds or (now_m - first_ts) >= 8.0:
                                    to_hide_batch.append((hwnd, pid))
                            else:
                                self._headless_hwnds.add(hwnd)
                                self._apply_headless_perf_for_mode(pid)
                                # Periodic staggered RAM trim every 5 mins on Ultra/Fast headless clients (skip in Turbo)
                                if self.headless_mode != "turbo" and now_m - self._headless_last_trim_ts.get(hwnd, 0.0) >= 300.0:
                                    to_trim_pids.append(pid)
                                    self._headless_last_trim_ts[hwnd] = now_m
                        elif hwnd in self._headless_hwnds and hwnd != self._pulsing_hwnd:
                            if self.headless_mode != "turbo" and now_m - self._headless_last_trim_ts.get(hwnd, 0.0) >= 300.0:
                                to_trim_pids.append(pid)
                                self._headless_last_trim_ts[hwnd] = now_m

                    if to_hide_batch:
                        self._batch_hide_headless(to_hide_batch)
                    if to_trim_pids:
                        self._schedule_staggered_ram_trim(to_trim_pids, initial_delay=0.2)

                    rows: list[tuple[int, int, str, bool]] = []
                    for hwnd, pid, title in wins:
                        is_vis = bool(u32.IsWindowVisible(hwnd))
                        is_hidden = (not is_vis) or (hwnd in self._headless_hwnds and hwnd != self._pulsing_hwnd)
                        label = self._resolve_window_label(hwnd, pid, title)
                        rows.append((hwnd, pid, label, is_hidden))

                    rows.sort(key=lambda r: (r[2].lower(), r[0]))
                    self.root.after(0, lambda r=rows: self._refresh_headless_ui(r))
                except Exception:
                    pass

                wait_s = max(2, int(self.headless_scan_interval)) if self.headless_enabled else 4
                self._headless_wake_evt.wait(timeout=wait_s)
                self._headless_wake_evt.clear()

        threading.Thread(target=loop, daemon=True).start()

    def _refresh_headless_ui(self, rows: list[tuple[int, int, str, bool]]) -> None:
        total = len(rows)
        hidden_cnt = sum(1 for _h, _p, _l, hid in rows if hid)

        if getattr(self, "headless_ctrl_sub", None):
            mtag = self._headless_mode_tag()
            if self.headless_enabled:
                txt = f"ON ({mtag}) • {hidden_cnt}/{total} hidden" if total else f"ON ({mtag}) • Waiting for clients"
                col = self.IOS_SKY if hidden_cnt else self.IOS_GREEN
            elif hidden_cnt > 0:
                txt = f"Manual • {hidden_cnt}/{total} hidden ({mtag})"
                col = self.IOS_SKY
            else:
                txt = f"OFF • {total} window{'s' if total != 1 else ''} visible"
                col = self.MUTED
            self.headless_ctrl_sub.configure(text=txt, fg=col)

        if getattr(self, "headless_tuning_sub", None):
            mtag = self._headless_mode_tag()
            if self.headless_enabled:
                t_txt = f"ON ({mtag}) • {hidden_cnt}/{total} hidden • Auto-scan {self.headless_scan_interval}s"
                t_col = self.IOS_SKY if hidden_cnt else self.IOS_GREEN
            elif hidden_cnt > 0:
                t_txt = f"Manual • {hidden_cnt}/{total} hidden • Click any account below"
                t_col = self.IOS_SKY
            else:
                t_txt = "OFF • Click toggle to auto-hide, or click an account below"
                t_col = self.MUTED
            self.headless_tuning_sub.configure(text=t_txt, fg=t_col)

        sig = tuple((h, l, hid) for h, _p, l, hid in rows)
        if sig == self._headless_last_list_sig or self._headless_list_frame is None:
            return
        self._headless_last_list_sig = sig

        host = self._headless_list_frame
        for ch in host.winfo_children():
            ch.destroy()

        if not rows:
            lbl = tk.Label(host, text="No Roblox clients running", fg=self.MUTED, bg="#0B0E14", font=("Segoe UI", 8), pady=10)
            lbl.pack(fill="x")
            if self._headless_wheel_fn:
                lbl.bind("<MouseWheel>", self._headless_wheel_fn, add="+")
        else:
            for hwnd, pid, label, is_hidden in rows:
                row_f = tk.Frame(host, bg="#131824", padx=8, pady=4, cursor="hand2")
                row_f.pack(fill="x", pady=1)

                dot_col = self.IOS_SKY if is_hidden else self.IOS_GREEN
                dot = tk.Label(row_f, text="●", fg=dot_col, bg="#131824", font=("Segoe UI", 7), cursor="hand2")
                dot.pack(side="left", padx=(0, 6))

                name_l = tk.Label(row_f, text=label, fg=self.TEXT, bg="#131824", font=("Segoe UI Semibold", 8), anchor="w", cursor="hand2")
                name_l.pack(side="left", fill="x", expand=True)

                st_txt = "Hidden" if is_hidden else "Visible"
                st_fg = self.IOS_SKY if is_hidden else self.IOS_GREEN
                st_bg = "#12283C" if is_hidden else "#132E21"
                pill = tk.Label(row_f, text=st_txt, fg=st_fg, bg=st_bg, font=("Segoe UI Semibold", 7), padx=7, pady=1, cursor="hand2")
                pill.pack(side="right")

                def _bind_row(w: tk.Widget, h=hwnd, p=pid, lb=label, rf=row_f, d=dot, nl=name_l) -> None:
                    w.bind("<Button-1>", lambda _e: self._run_action(f"Toggling {lb}…", self._act_toggle_single_headless, h, p, lb))
                    w.bind("<Enter>", lambda _e: (rf.configure(bg="#1B2334"), d.configure(bg="#1B2334"), nl.configure(bg="#1B2334")))
                    w.bind("<Leave>", lambda _e: (rf.configure(bg="#131824"), d.configure(bg="#131824"), nl.configure(bg="#131824")))
                    if self._headless_wheel_fn:
                        w.bind("<MouseWheel>", self._headless_wheel_fn, add="+")

                for w in (row_f, dot, name_l, pill):
                    _bind_row(w)

        if self._headless_list_canvas is not None:
            self._headless_list_canvas.update_idletasks()
            req_h = max(36, min(116, host.winfo_reqheight()))
            self._headless_list_canvas.configure(height=req_h, scrollregion=self._headless_list_canvas.bbox("all"))

    def _restore_all_headless_on_exit(self) -> None:
        """Restore any SW_HIDE headless windows on exit so users are never left with orphaned invisible Roblox clients."""
        u32 = ctypes.windll.user32
        try:
            wins = self._collect_roblox_windows_detailed()
            pid_map = {h: p for h, p, _t in wins}
            for hwnd in list(self._headless_hwnds):
                if u32.IsWindow(hwnd):
                    self._set_hwnd_headless(hwnd, pid_map.get(hwnd, 0), hide=False, manual=False)
        except Exception:
            pass

    def _build_team_sort_map(self) -> dict[str, tuple[int, int]]:
        id_to_user = {int(a["id"]): str(a["username"]).lower() for a in self.accounts if a.get("id") is not None and a.get("username")}
        rank_map: dict[str, tuple[int, int]] = {}
        for t_idx, fav in enumerate(self.favourites):
            for m_idx, aid in enumerate(self.team_accounts.get(str(fav.get("id")), [])):
                uname = id_to_user.get(int(aid))
                if uname and uname not in rank_map:
                    rank_map[uname] = (t_idx, m_idx)
        return rank_map

    def _build_team_label_map(self) -> dict[str, tuple[str, str]]:
        id_to_user = {int(a["id"]): str(a["username"]) for a in self.accounts if a.get("id") is not None and a.get("username")}
        active_ids = self._active_account_ids()
        label_map: dict[str, tuple[str, str]] = {}

        # Prefer the favourite/team with the most currently running accounts when an account belongs to >1 team
        # (so e.g. launching MAIN TEAM always labels its members MAIN TEAM even if they also exist in another team)
        scored_favs = []
        for idx, fav in enumerate(self.favourites):
            fid_s = str(fav.get("id"))
            fav_name = str(fav.get("name", "")).strip()
            if not fav_name:
                continue
            members = self.team_accounts.get(fid_s, [])
            active_cnt = sum(1 for a in members if int(a) in active_ids) if members else 0
            # Small priority boost for full active match & MAIN TEAM when tied
            full_match = 1 if (members and active_cnt == len(members)) else 0
            is_main = 1 if "MAIN" in fav_name.upper() else 0
            scored_favs.append((-full_match, -active_cnt, -is_main, idx, fav_name, members))
        scored_favs.sort()

        for _fm, _ac, _im, _idx, fav_name, members in scored_favs:
            for aid in members:
                uname = id_to_user.get(int(aid))
                if uname and uname.lower() not in label_map:
                    label_map[uname.lower()] = (uname, fav_name)

        # Fallback: show clean Username badge for known RoALT accounts not yet assigned to a team
        for uname in id_to_user.values():
            if uname.lower() not in label_map:
                label_map[uname.lower()] = (uname, "")
        return label_map

    def _toggle_human_afk(self) -> None:
        self.human_afk_enabled = not self.human_afk_enabled
        self.human_afk_toggle.set_state(self.human_afk_enabled)
        self._afk_due_ts.clear()
        self._save_settings()
        if self.human_afk_enabled:
            self._set_toast("Human-Like Anti-AFK ON (staggered)", self.IOS_GREEN)
            self._log("Human-Like Anti-AFK enabled (per-alt staggered schedule + varied camera)", "ok")
        else:
            self._next_keepalive_ts = time.monotonic() + 60.0
            self._set_toast("Human-Like Anti-AFK OFF (classic sync)", self.MUTED)
            self._log("Human-Like Anti-AFK disabled (classic synchronized Anti-AFK)", "info")

    def _toggle_badges(self) -> None:
        self.badges_enabled = not self.badges_enabled
        self.badge_toggle.set_state(self.badges_enabled)
        self._save_settings()
        if not self.badges_enabled:
            self._clear_all_badges()
            self._set_toast("Window Team Labels OFF", self.MUTED)
        else:
            self._refresh_badges_now()
            self._set_toast("Window Team Labels ON", self.IOS_SKY)

    def _attach_badge_to_owner(self, win: tk.Toplevel, owner_hwnd: int) -> None:
        try:
            u32 = ctypes.windll.user32
            hwnd = u32.GetParent(win.winfo_id()) or win.winfo_id()
            ex = u32.GetWindowLongW(hwnd, -20)
            u32.SetWindowLongW(hwnd, -20, ex | 0x00080000 | 0x00000020 | 0x00000080 | 0x08000000)
            if hasattr(u32, "SetWindowLongPtrW"):
                u32.SetWindowLongPtrW.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
                u32.SetWindowLongPtrW.restype = ctypes.c_void_p
                u32.SetWindowLongPtrW(hwnd, -8, owner_hwnd)
            else:
                u32.SetWindowLongW(hwnd, -8, owner_hwnd)
            pref = ctypes.c_int(2)
            ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, 33, ctypes.byref(pref), ctypes.sizeof(pref))
        except Exception:
            pass

    def _is_point_on_owner(self, owner_hwnd: int, px: int, py: int) -> bool:
        class POINT(ctypes.Structure):
            _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]
        u32 = ctypes.windll.user32
        hit = u32.WindowFromPoint(POINT(px, py))
        if not hit:
            return False
        root_hit = u32.GetAncestor(hit, 2) or hit
        return int(root_hit) == int(owner_hwnd)

    def _clear_all_badges(self) -> None:
        for _hwnd, (win, *_rest) in list(self._badge_windows.items()):
            try:
                win.destroy()
            except Exception:
                pass
        self._badge_windows.clear()

    def _badge_discover_loop(self) -> None:
        try:
            if self.badges_enabled:
                self._refresh_badges_now()
        except Exception:
            pass
        self.root.after(2000, self._badge_discover_loop)

    @staticmethod
    def _compact_team_tag(team_name: str, narrow: bool) -> str:
        if not narrow:
            return f" {team_name} "
        s = team_name.strip()
        m = re.match(r"(?i)^team\s+([a-z]\s*\d+|\d+)$", s)
        if m:
            tok = re.sub(r"\s+", "", m.group(1)).upper()
            return f" {('T' + tok) if tok[0].isdigit() else tok} "
        if s.upper().endswith(" TEAM") and len(s) > 5:
            return f" {s[:-5].strip()[:5]} "
        return f" {s[:6]} "

    def _badge_follow_loop(self) -> None:
        try:
            if self.badges_enabled and self._badge_windows:
                class RECT(ctypes.Structure):
                    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]
                u32 = ctypes.windll.user32
                for rbx_hwnd, (bw, _u, _t, _txt, _bw_w) in list(self._badge_windows.items()):
                    if not bw.winfo_exists():
                        continue
                    if (
                        not u32.IsWindow(rbx_hwnd)
                        or not u32.IsWindowVisible(rbx_hwnd)
                        or u32.IsIconic(rbx_hwnd)
                        or rbx_hwnd in self._headless_hwnds
                        or rbx_hwnd == self._pulsing_hwnd
                    ):
                        if bw.state() != "withdrawn":
                            bw.withdraw()
                        continue
                    rc = RECT()
                    if not u32.GetWindowRect(rbx_hwnd, ctypes.byref(rc)):
                        continue
                    win_w, win_h = rc.right - rc.left, rc.bottom - rc.top
                    if win_w < 140 or win_h < 90:
                        if bw.state() != "withdrawn":
                            bw.withdraw()
                        continue
                    is_zoom = bool(u32.IsZoomed(rbx_hwnd))
                    bx = rc.left + (34 if is_zoom else 28)
                    by = max(0, rc.top + (12 if is_zoom else 5))
                    avail_w = max(92, win_w - 146)
                    if self._is_point_on_owner(rbx_hwnd, rc.left + 40, by + 9) or self._is_point_on_owner(rbx_hwnd, bx + 20, by + 10):
                        if bw.state() == "withdrawn":
                            bw.deiconify()
                        bw.geometry(f"{avail_w}x21+{bx}+{by}")
                    else:
                        if bw.state() != "withdrawn":
                            bw.withdraw()
        except Exception:
            pass
        self.root.after(80, self._badge_follow_loop)

    def _refresh_badges_now(self) -> None:
        if not self.badges_enabled:
            self._clear_all_badges()
            return
        label_map = self._build_team_label_map()
        if not label_map:
            return
        wins = self._collect_roblox_windows()

        class RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

        u32 = ctypes.windll.user32
        team_pills = ["#0A84FF", "#22A055", "#7C3AED", "#D97706", "#E11D48", "#0891B2", "#4F46E5", "#0D9488"]
        team_idx_map = {str(f.get("name", "")).strip(): idx for idx, f in enumerate(self.favourites)}
        sorted_unames = sorted(label_map.keys(), key=len, reverse=True)

        seen_hwnds: set[int] = set()
        for hwnd, title in wins:
            if (
                not u32.IsWindowVisible(hwnd)
                or u32.IsIconic(hwnd)
                or hwnd in self._headless_hwnds
                or hwnd == self._pulsing_hwnd
            ):
                continue
            rc = RECT()
            if not u32.GetWindowRect(hwnd, ctypes.byref(rc)):
                continue
            win_w, win_h = rc.right - rc.left, rc.bottom - rc.top
            if win_w < 140 or win_h < 90:
                continue

            token = re.split(r"[\s·\-–—]+", title.strip())[0].lower() if title.strip() else ""
            match = label_map.get(token)
            if not match:
                t_low = title.lower()
                for u in sorted_unames:
                    if t_low.startswith(u) and (len(t_low) == len(u) or not t_low[len(u)].isalnum()):
                        match = label_map[u]
                        break
            if not match:
                continue

            uname, team_name = match
            narrow = win_w < 305
            tag_text = self._compact_team_tag(team_name, narrow) if team_name else ""
            u_font = ("Segoe UI Semibold", 7 if narrow else 8)
            sig = f"{uname}|{tag_text}|{int(narrow)}"
            pill_col = team_pills[team_idx_map.get(team_name, 0) % len(team_pills)] if team_name else "#FFFFFF"
            seen_hwnds.add(hwnd)

            is_zoom = bool(u32.IsZoomed(hwnd))
            bx = rc.left + (34 if is_zoom else 28)
            by = max(0, rc.top + (12 if is_zoom else 5))
            bh = 21
            avail_w = max(92, win_w - 146)
            uncovered = self._is_point_on_owner(hwnd, rc.left + 40, by + 9) or self._is_point_on_owner(hwnd, bx + 20, by + 10)

            existing = self._badge_windows.get(hwnd)
            if existing is None or not existing[0].winfo_exists():
                bw = tk.Toplevel(self.root)
                bw.overrideredirect(True)
                bw.attributes("-topmost", False)
                bw.attributes("-alpha", 0.99)
                bw.configure(bg="#FFFFFF")
                inner = tk.Frame(bw, bg="#FFFFFF")
                inner.pack(fill="both", expand=True)

                team_l = tk.Label(inner, text=tag_text, fg="#FFFFFF", bg=pill_col, font=("Segoe UI Semibold", 7), padx=3 if tag_text else 0, pady=0)
                if tag_text:
                    team_l.pack(side="right", padx=(2, 1), pady=2)

                user_l = tk.Label(inner, text=uname, fg="#0F172A", bg="#FFFFFF", font=u_font, anchor="w", padx=1)
                user_l.pack(side="left", fill="x", expand=True)

                bw.geometry(f"{avail_w}x{bh}+{bx}+{by}")
                bw.update_idletasks()
                self._attach_badge_to_owner(bw, hwnd)
                if not uncovered:
                    bw.withdraw()
                self._badge_windows[hwnd] = (bw, user_l, team_l, sig, avail_w)
            else:
                bw, user_l, team_l, old_sig, _old_w = existing
                if old_sig != sig:
                    user_l.configure(text=uname, font=u_font)
                    team_l.configure(text=tag_text, bg=pill_col, padx=3 if tag_text else 0)
                    if tag_text:
                        team_l.pack(side="right", padx=(2, 1), pady=2)
                    else:
                        team_l.pack_forget()
                self._badge_windows[hwnd] = (bw, user_l, team_l, sig, avail_w)
                if uncovered:
                    if bw.state() == "withdrawn":
                        bw.deiconify()
                    bw.geometry(f"{avail_w}x{bh}+{bx}+{by}")
                else:
                    if bw.state() != "withdrawn":
                        bw.withdraw()

        for hwnd in list(self._badge_windows.keys()):
            if hwnd not in seen_hwnds:
                try:
                    self._badge_windows[hwnd][0].destroy()
                except Exception:
                    pass
                del self._badge_windows[hwnd]

        try:
            self.root.lift()
        except Exception:
            pass

    def _act_tile(self, micro: bool) -> str:
        # Only align currently visible windows — NEVER forcibly unhide hidden/headless instances!
        # (Use Show All to unhide everything.)
        u32_pre = ctypes.windll.user32
        wins_pre = self._collect_roblox_windows_detailed()
        has_hidden = bool(self._headless_hwnds) or any(not u32_pre.IsWindowVisible(h) for h, _p, _t in wins_pre)

        tiled = 0
        if not micro:
            self._micro_grid_active = False
            # Skip RoALT tile_windows when any window is hidden because RoALT would unhide it
            if not has_hidden:
                try:
                    res = self.mcp.call_tool("tile_windows", {"micro": False})
                    tiled = res.get("tiled") if isinstance(res, dict) else 0
                except Exception:
                    tiled = 0

        if not self.accounts or not self.favourites:
            try:
                data = self.mcp.call_tool("status", {})
                if isinstance(data, list) and data:
                    snap = data[0].get("data", {})
                    self.accounts = snap.get("accounts", self.accounts)
                    self.favourites = snap.get("favourites", self.favourites)
            except Exception:
                pass

        if not micro:
            time.sleep(0.45)
        wins = self._collect_roblox_windows()
        if not wins:
            return f"{'Micro tiled' if micro else 'Tiled'} {tiled} windows"

        class RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

        u32 = ctypes.windll.user32
        slots: list[tuple[int, int, int, int]] = []
        valid_wins: list[tuple[int, str]] = []
        for hwnd, title in wins:
            if (
                not u32.IsWindowVisible(hwnd)
                or u32.IsIconic(hwnd)
                or hwnd in self._headless_hwnds
                or hwnd == self._pulsing_hwnd
            ):
                continue
            rc = RECT()
            if u32.GetWindowRect(hwnd, ctypes.byref(rc)):
                w, h = rc.right - rc.left, rc.bottom - rc.top
                if w >= 80 and h >= 60:
                    slots.append((rc.left, rc.top, w, h))
                    valid_wins.append((hwnd, title))

        if len(valid_wins) < (1 if micro else 2):
            self.root.after(60, lambda: self.root.attributes("-topmost", True))
            return f"{'Micro tiled' if micro else 'Tiled'} {tiled} windows"

        slots.sort(key=lambda s: s[1])
        rows_clustered: list[list[tuple[int, int, int, int]]] = []
        for s in slots:
            if not rows_clustered or abs(s[1] - rows_clustered[-1][0][1]) > 40:
                rows_clustered.append([s])
            else:
                rows_clustered[-1].append(s)
        ordered_slots: list[tuple[int, int, int, int]] = []
        for row_s in rows_clustered:
            row_s.sort(key=lambda s: s[0])
            ordered_slots.extend(row_s)

        rank_map = self._build_team_sort_map()
        sorted_unames = sorted(rank_map.keys(), key=len, reverse=True)

        def sort_key(item: tuple[int, str]) -> tuple[int, int, str, int]:
            hwnd, title = item
            token = re.split(r"[\s·\-–—]+", title.strip())[0].lower() if title.strip() else ""
            if token in rank_map:
                t_idx, m_idx = rank_map[token]
                return (t_idx, m_idx, token, hwnd)
            t_low = title.lower()
            for uname in sorted_unames:
                if t_low.startswith(uname) and (len(t_low) == len(uname) or not t_low[len(uname)].isalnum()):
                    t_idx, m_idx = rank_map[uname]
                    return (t_idx, m_idx, uname, hwnd)
            return (9999, 9999, token, hwnd)

        valid_wins.sort(key=sort_key)

        if micro:
            # Custom 10-per-row tight Micro Grid (compensates Windows 11 DWM invisible 7px side/bottom borders)
            wa = RECT()
            if not u32.SystemParametersInfoW(0x0030, 0, ctypes.byref(wa), 0):  # SPI_GETWORKAREA
                wa.left, wa.top = 0, 0
                wa.right = u32.GetSystemMetrics(0)
                wa.bottom = u32.GetSystemMetrics(1)
            wa_w = max(320, wa.right - wa.left)
            wa_h = max(240, wa.bottom - wa.top)
            n = len(valid_wins)

            # Measure actual DWM invisible border margins from first valid window (Win11 default: L=7, T=0, R=7, B=7)
            bl, bt, br, bb = 7, 0, 7, 7
            try:
                dwm = ctypes.windll.dwmapi
                rc0, ext0 = RECT(), RECT()
                if u32.GetWindowRect(valid_wins[0][0], ctypes.byref(rc0)) and dwm.DwmGetWindowAttribute(
                    valid_wins[0][0], 9, ctypes.byref(ext0), ctypes.sizeof(ext0)
                ) == 0:
                    bl = max(0, min(16, ext0.left - rc0.left))
                    bt = max(0, min(16, ext0.top - rc0.top))
                    br = max(0, min(16, rc0.right - ext0.right))
                    bb = max(0, min(16, rc0.bottom - ext0.bottom))
            except Exception:
                pass

            cols = 8
            gap_x, gap_y = 2, 2
            rows = max(1, math.ceil(n / cols))
            vis_w = max(140, (wa_w - (cols - 1) * gap_x) // cols)
            max_row_h = max(180, int(vis_w * 0.85))
            vis_h = max(120, min(max_row_h, (wa_h - (rows - 1) * gap_y) // rows))
            win_w = vis_w + bl + br
            win_h = vis_h + bt + bb

            flags_resize = 0x0004 | 0x0010 | 0x0400 | 0x4000  # NOZORDER | NOACTIVATE | NOSENDCHANGING | ASYNCWINDOWPOS
            new_layout: dict[int, tuple[int, int, int, int]] = {}
            target_slots: list[tuple[int, int, int]] = []
            for idx, (hwnd, _title) in enumerate(valid_wins):
                r, c = divmod(idx, cols)
                sx = wa.left + c * (vis_w + gap_x) - bl
                sy = wa.top + r * (vis_h + gap_y) - bt
                if u32.IsZoomed(hwnd) or u32.IsIconic(hwnd):
                    u32.ShowWindowAsync(hwnd, 9)
                target_slots.append((hwnd, sx, sy))
                new_layout[hwnd] = (sx, sy, win_w, win_h)

            # Verified multi-pass apply so waking/low-FPS windows snap cleanly into exact 8/row slots with zero overlap
            for attempt in range(5):
                changed = 0
                for hwnd, sx, sy in target_slots:
                    rc_chk = RECT()
                    if attempt == 0 or not u32.GetWindowRect(hwnd, ctypes.byref(rc_chk)) or (
                        abs(rc_chk.left - sx) > 2
                        or abs(rc_chk.top - sy) > 2
                        or abs((rc_chk.right - rc_chk.left) - win_w) > 2
                        or abs((rc_chk.bottom - rc_chk.top) - win_h) > 2
                    ):
                        u32.SetWindowPos(hwnd, 0, sx, sy, win_w, win_h, flags_resize)
                        changed += 1
                if attempt > 0 and changed == 0:
                    break
                time.sleep(0.18)
            self._last_tile_layout = new_layout
            self._micro_grid_active = True
        elif tiled < len(valid_wins):
            # Fallback when RoALT says "monitor unreadable" (tiled=0):
            # Match RoALT's exact aspect-balanced grid (e.g. 7-8 -> 4x2 = 480x516 on 1920x1032!)
            wa = RECT()
            if not u32.SystemParametersInfoW(0x0030, 0, ctypes.byref(wa), 0):  # SPI_GETWORKAREA
                wa.left, wa.top = 0, 0
                wa.right = u32.GetSystemMetrics(0)
                wa.bottom = u32.GetSystemMetrics(1)
            wa_w = max(320, wa.right - wa.left)
            wa_h = max(240, wa.bottom - wa.top)
            n = len(valid_wins)
            # Choose (cols, rows) using log aspect ratio (landscape target ~1.45) so 4 wins -> 2x2 (960x516), never 4x1 tall strips!
            best = None
            for c in range(1, n + 1):
                r = math.ceil(n / c)
                cw, ch = wa_w / c, wa_h / r
                empty = c * r - n
                score = abs(math.log(max(0.05, cw / max(1.0, ch)) / 1.45)) + empty * 0.14
                if best is None or score < best[0]:
                    best = (score, c, r)
            cols, rows = best[1], best[2]
            cell_w = max(200, wa_w // cols)
            cell_h = max(165, wa_h // rows)
            flags_resize = 0x0004 | 0x0010 | 0x0400  # NOZORDER | NOACTIVATE | NOSENDCHANGING (bypasses Roblox 800x600 min clamp)
            new_layout: dict[int, tuple[int, int, int, int]] = {}
            for idx, (hwnd, _title) in enumerate(valid_wins):
                r, c = divmod(idx, cols)
                sx = wa.left + c * cell_w
                sy = wa.top + r * cell_h
                if u32.IsZoomed(hwnd) or u32.IsIconic(hwnd):
                    u32.ShowWindow(hwnd, 9)  # SW_RESTORE only if maximized/minimized
                u32.SetWindowPos(hwnd, 0, sx, sy, cell_w, cell_h, flags_resize)
                new_layout[hwnd] = (sx, sy, cell_w, cell_h)
            self._last_tile_layout = new_layout
        else:
            # RoALT natively tiled all windows -> let RoALT own sizes, just swap slots into Team order
            self._last_tile_layout.clear()
            flags = 0x0001 | 0x0004 | 0x0010 | 0x0400  # NOSIZE | NOZORDER | NOACTIVATE | NOSENDCHANGING
            for (hwnd, _title), (sx, sy, _sw, _sh) in zip(valid_wins, ordered_slots):
                u32.SetWindowPos(hwnd, 0, sx, sy, 0, 0, flags)

        if self.badges_enabled:
            self.root.after(80, self._refresh_badges_now)
        self.root.after(60, lambda: self.root.attributes("-topmost", True))
        return f"{'Micro-tiled' if micro else 'Team-tiled'} {len(valid_wins)} (by Team)"

    def _tile_layout_guard_loop(self) -> None:
        """Keep Micro Grid (8/row) responsive when clients join/leave and stop RoALT from reverting window widths.
        Never shrinks or un-maximizes a window the user put into fullscreen/maximized mode."""
        try:
            u32 = ctypes.windll.user32
            # Never interfere while left mouse button is held (user dragging/resizing)
            if not (u32.GetAsyncKeyState(0x01) & 0x8000):
                class RECT(ctypes.Structure):
                    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

                sw = u32.GetSystemMetrics(0) or 1920
                sh = u32.GetSystemMetrics(1) or 1080

                def _is_full_or_max(h: int) -> bool:
                    if u32.IsZoomed(h):
                        return True
                    r = RECT()
                    if u32.GetWindowRect(h, ctypes.byref(r)):
                        return (r.right - r.left) >= int(sw * 0.88) and (r.bottom - r.top) >= int(sh * 0.88)
                    return False

                # Auto-reflow responsive 8/row Micro Grid ONLY when no client is maximized/fullscreen!
                if self._micro_grid_active and not self.headless_enabled and not self._busy:
                    all_vis = [
                        h for h, _t in self._collect_roblox_windows()
                        if u32.IsWindowVisible(h) and not u32.IsIconic(h)
                        and h not in self._headless_hwnds and h != self._pulsing_hwnd
                    ]
                    if any(_is_full_or_max(h) for h in all_vis):
                        for h in all_vis:
                            if _is_full_or_max(h):
                                self._last_tile_layout.pop(h, None)
                    else:
                        vis_set = set(all_vis)
                        if vis_set and vis_set != set(self._last_tile_layout.keys()):
                            threading.Thread(target=self._act_tile, args=(True,), daemon=True).start()
                            return

                if self._last_tile_layout:
                    flags = 0x0004 | 0x0010 | 0x0400  # NOZORDER | NOACTIVATE | NOSENDCHANGING
                    for hwnd, (sx, sy, cw, ch) in list(self._last_tile_layout.items()):
                        if not u32.IsWindow(hwnd):
                            self._last_tile_layout.pop(hwnd, None)
                            continue
                        if (
                            not u32.IsWindowVisible(hwnd)
                            or u32.IsIconic(hwnd)
                            or hwnd in self._headless_hwnds
                            or hwnd == self._pulsing_hwnd
                        ):
                            continue
                        if _is_full_or_max(hwnd):
                            self._last_tile_layout.pop(hwnd, None)
                            continue
                        rc = RECT()
                        if not u32.GetWindowRect(hwnd, ctypes.byref(rc)):
                            continue
                        cur_x, cur_y = rc.left, rc.top
                        cur_w, cur_h = rc.right - rc.left, rc.bottom - rc.top
                        # If user manually dragged window away from its tiled slot, unpin it
                        if abs(cur_x - sx) > 12 or abs(cur_y - sy) > 12:
                            self._last_tile_layout.pop(hwnd, None)
                            self._micro_grid_active = False
                            continue
                        # Same slot (sx, sy) but RoALT/Roblox reverted its width/height -> snap back cleanly!
                        if abs(cur_w - cw) > 4 or abs(cur_h - ch) > 4:
                            u32.SetWindowPos(hwnd, 0, sx, sy, cw, ch, flags)
        except Exception:
            pass
        finally:
            self.root.after(2000, self._tile_layout_guard_loop)

    def _win32_roblox_windows(self, action: str) -> int:
        u32 = ctypes.windll.user32
        wins = self._collect_roblox_windows_detailed()
        SW_SHOW, SW_MINIMIZE, SW_RESTORE = 5, 6, 9
        SWP_FLAGS = 0x0002 | 0x0001 | 0x0040 | 0x0400
        SWP_EXACT = 0x0004 | 0x0010 | 0x0400
        for hwnd, pid, _title in wins:
            if action == "restore":
                was_headless = (hwnd in self._headless_hwnds) or (not u32.IsWindowVisible(hwnd))
                if was_headless:
                    self._set_hwnd_headless(hwnd, pid, hide=False, manual=self.headless_enabled)
                elif u32.IsIconic(hwnd):
                    u32.ShowWindow(hwnd, SW_RESTORE)
                else:
                    u32.ShowWindow(hwnd, SW_SHOW)
                # Preserve exact tiled size so SW_RESTORE never blows windows back up to 816x638!
                saved = self._last_tile_layout.get(hwnd)
                if saved:
                    sx, sy, cw, ch = saved
                    u32.SetWindowPos(hwnd, 0, sx, sy, cw, ch, SWP_EXACT)
                else:
                    u32.SetWindowPos(hwnd, 0, 0, 0, 0, 0, SWP_FLAGS)
            elif action == "minimize":
                if hwnd in self._headless_hwnds:
                    continue
                if not u32.IsIconic(hwnd) and not u32.IsZoomed(hwnd) and hwnd not in self._last_tile_layout:
                    class RECT(ctypes.Structure):
                        _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]
                    rc = RECT()
                    if u32.GetWindowRect(hwnd, ctypes.byref(rc)):
                        w, h = rc.right - rc.left, rc.bottom - rc.top
                        if w >= 120 and h >= 100:
                            self._last_tile_layout[hwnd] = (rc.left, rc.top, w, h)
                u32.ShowWindow(hwnd, SW_MINIMIZE)
        if action == "restore":
            self._headless_wake_evt.set()
        return len(wins)

    def _act_window(self, what: str) -> str:
        # Unified with Headless Mode so Hide All & Show All never fight or confuse state!
        if what == "minimize":
            return self._act_headless_hide_all()
        return self._act_headless_show_all()

    def _act_play_again(self) -> str:
        res = self.mcp.call_tool("retry_relaunch", {})
        if isinstance(res, dict) and "retried" in res:
            return f"Retried {res['retried']} relaunch(es)"
        return "Retried dropped accounts"

    def _recent_single_instance_crash(self, since_ts: float) -> bool:
        """Detect Roblox 0.750 SingleInstanceGuard.cpp(146) / WebPlay NoReload 0.1s crash from recent logs."""
        try:
            logs_dir = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Roblox", "logs")
            if not os.path.isdir(logs_dir):
                return False
            for fname in os.listdir(logs_dir):
                if not fname.endswith(".log") or "CrashHandler" in fname:
                    continue
                fpath = os.path.join(logs_dir, fname)
                try:
                    st = os.stat(fpath)
                    if st.st_mtime < since_ts - 1.5 or st.st_size > 6000:
                        continue
                    with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                        txt = f.read(3000)
                    if "SingleInstanceGuard" in txt or "WebPlay NoReload with Tray only" in txt or "Invalid window handle" in txt:
                        return True
                except Exception:
                    continue
        except Exception:
            pass
        return False

    def _act_launch_fav(self, fav_id: int, fav_name: str) -> str:
        args: dict[str, Any] = {"favouriteId": fav_id}
        if self.custom_fps is not None:
            args["fpsCap"] = clamp_roalt_fps(self.custom_fps)

        # Snapshot previous bulkProgress so we never accidentally learn a stale previous team!
        self._pending_learn_prev_bp = self._last_bp_sync_sig
        try:
            pre = self.mcp.call_tool("status", {})
            if isinstance(pre, list) and pre:
                bp0 = pre[0].get("data", {}).get("bulkProgress") or {}
                items0 = bp0.get("items") or []
                l0 = sorted({int(it["accountId"]) for it in items0 if it.get("accountId") is not None})
                self._pending_learn_prev_bp = (
                    bp0.get("favouriteId"),
                    str(bp0.get("label") or bp0.get("name") or ""),
                    tuple(l0),
                    bool(bp0.get("done", False)),
                )
        except Exception:
            pass

        t0 = time.time()
        self.mcp.call_tool("launch_favourite", args)
        self._pending_learn_fav_id = fav_id
        for delay in (0.4, 0.7, 1.0, 1.5, 2.0):
            time.sleep(delay)
            try:
                data = self.mcp.call_tool("status", {})
                if isinstance(data, list) and data:
                    snap = data[0].get("data", {})
                    self.favourites = self._sorted_favourites(snap.get("favourites", self.favourites))
                    self.accounts = snap.get("accounts", self.accounts)
                    if self._reconcile_teams_from_snapshot(snap):
                        if self.active_tab == 1 and not self._is_holding_btn:
                            self.root.after(0, self._rebuild_teams_grid)
                        if self.badges_enabled:
                            self.root.after(0, self._refresh_badges_now)
            except Exception:
                pass

            # Catch Roblox 0.750 SingleInstanceGuard 0.1s crash immediately & auto-heal!
            if self._recent_single_instance_crash(t0):
                self._log(f"⚠ SingleInstanceGuard crash on {fav_name} → Auto-fixing…", "warn")
                self._set_toast(f"Launch bug on {fav_name} → Fixing…", self.IOS_AMBER)
                self._act_fix_launch()
                time.sleep(1.2)
                self._set_toast(f"Retrying {fav_name}…", self.IOS_AMBER)
                self.mcp.call_tool("launch_favourite", args)
                self._log(f"✓ Auto-fixed & relaunched {fav_name}", "ok")
                return f"Fixed & started {fav_name} ({self.custom_fps} FPS)"

        return f"Started {fav_name} ({self.custom_fps} FPS)"

    # ==================== DROP BANNER & SELF-HEALING RECON ====================

    def _find_dropped_teams(self) -> list[tuple[int, str, list[int], list[str]]]:
        active_ids = self._active_account_ids()
        id_to_acc = {int(a["id"]): a for a in self.accounts if a.get("id") is not None}
        dropped: list[tuple[int, str, list[int], list[str]]] = []
        for fav in self.favourites:
            fid = fav.get("id")
            if fid is None:
                continue
            mapped = self.team_accounts.get(str(fid), [])
            if len(mapped) < 2:
                continue
            online = [aid for aid in mapped if aid in active_ids]
            missing = [aid for aid in mapped if aid not in active_ids]
            if online and missing:
                names = [str(id_to_acc.get(aid, {}).get("username", f"#{aid}")) for aid in missing]
                dropped.append((int(fid), str(fav.get("name", f"Team #{fid}")), missing, names))
        return dropped

    def _refresh_drop_banner(self) -> None:
        dropped = self._find_dropped_teams()
        sig = tuple((fid, tuple(mids)) for fid, _n, mids, _mn in dropped)
        if sig == self._last_drop_sig:
            return
        self._last_drop_sig = sig

        for ch in self.drop_banner_host.winfo_children():
            ch.destroy()

        if not dropped:
            self.drop_banner_host.pack_forget()
            self.root.after(10, self._fit_height)
            return

        fid, tname, _mids, mnames = dropped[0]
        who = mnames[0] if len(mnames) == 1 else f"{len(mnames)} dropped"
        extra = f" (+{len(dropped)-1})" if len(dropped) > 1 else ""

        wrap = tk.Frame(self.drop_banner_host, bg="#6B4A1B", padx=1, pady=1)
        wrap.pack(fill="x", pady=(0, 6))
        bar = tk.Frame(wrap, bg="#261E14", padx=8, pady=5)
        bar.pack(fill="x")

        tk.Label(bar, text="⚠", fg=self.IOS_AMBER, bg="#261E14", font=("Segoe UI", 9)).pack(side="left", padx=(0, 5))
        tk.Label(bar, text=f"{tname}: {who}{extra}", fg="#FDE68A", bg="#261E14", font=("Segoe UI Semibold", 8), anchor="w").pack(side="left", fill="x", expand=True)

        b_rb = GlassMiniButton(
            bar, "↻ Recon",
            lambda f_id=fid, f_name=tname: self._run_action(f"Reconnecting {f_name}…", self._act_recon_team, f_id, f_name),
            parent_bg="#261E14", fill_idle="#D97706", fill_hover="#F59E0B",
            border_idle="#FBBF24", text_color="#FFFFFF", width=58, height=22, radius=7, font_size=7,
        )
        b_rb.pack(side="right")
        self.tip.attach(b_rb, f"1-Click reconnect missing account(s) in {tname} with auto 4s launch fix.")

        first_child = next((c for c in self.page_controls.winfo_children() if c is not self.drop_banner_host), None)
        if first_child is not None:
            self.drop_banner_host.pack(fill="x", before=first_child)
        else:
            self.drop_banner_host.pack(fill="x")
        self.root.after(10, self._fit_height)

    def _watch_pid_alive(self, pid: int, seconds: float = 7.0) -> bool:
        k32 = ctypes.windll.kernel32
        h = k32.OpenProcess(0x00100000 | 0x1000, False, int(pid))
        if not h:
            return False
        try:
            return k32.WaitForSingleObject(h, int(seconds * 1000)) == 258
        finally:
            k32.CloseHandle(h)

    def _close_account_starting_instances(self, account_id: int) -> None:
        try:
            data = self.mcp.call_tool("status", {})
            if isinstance(data, list) and data:
                for inst in data[0].get("data", {}).get("instances", []):
                    if inst.get("accountId") == account_id:
                        st = inst.get("state")
                        if isinstance(st, dict):
                            st = st.get("kind")
                        if str(st).lower() == "starting":
                            iid = inst.get("id") or inst.get("instanceId")
                            if iid:
                                try:
                                    self.mcp.call_tool("close", {"id": iid, "force": True})
                                except Exception:
                                    pass
        except Exception:
            pass

    def _act_recon_team(self, fav_id: int, fav_name: str) -> str:
        # Cancel any stuck RoALT batch first so single-account recon isn't blocked
        try:
            self.mcp.call_tool("cancel_batch", {})
        except Exception:
            pass

        data = self.mcp.call_tool("status", {})
        if not (isinstance(data, list) and data):
            raise RuntimeError("Could not read RoALT status")
        snap = data[0].get("data", {})
        insts = snap.get("instances", [])
        accts = {int(a["id"]): a for a in snap.get("accounts", []) if a.get("id") is not None}

        mapped = self.team_accounts.get(str(fav_id), [])
        if not mapped:
            self.root.after(0, lambda: self._open_team_picker(fav_id, fav_name))
            return f"Pick accounts for {fav_name} (✎)"

        # Close any stuck 'starting' or recoverable 'disconnected' instances in this team first
        for inst in insts:
            aid = inst.get("accountId")
            if aid is None or int(aid) not in mapped:
                continue
            st = inst.get("state")
            if isinstance(st, dict):
                st = st.get("kind")
            st_l = str(st or "").lower()
            note_l = str(inst.get("note") or "").lower()
            has_gate = any(k in note_l for k in ("human check", "lock", "challenge", "captcha"))
            if st_l == "starting" or (st_l == "disconnected" and not has_gate):
                iid = inst.get("id") or inst.get("instanceId")
                if iid:
                    try:
                        self.mcp.call_tool("close", {"id": iid, "force": True})
                    except Exception:
                        pass

        active_ids: set[int] = set()
        for inst in insts:
            st = inst.get("state")
            if isinstance(st, dict):
                st = st.get("kind")
            if str(st).lower() in ("ingame", "joining") and inst.get("accountId") is not None:
                active_ids.add(int(inst["accountId"]))

        missing = [aid for aid in mapped if aid not in active_ids]
        if not missing:
            return f"{fav_name} already full ({len(mapped)}/{len(mapped)})"

        ready, locked = [], []
        for aid in missing:
            a = accts.get(aid, {})
            if a.get("status") != "valid":
                locked.append(str(a.get("username", f"#{aid}")))
            else:
                ready.append(aid)

        if not ready:
            return f"Locked: {', '.join(locked[:2])} (Unlock in RoALT)"

        reconnected = 0
        auto_fixed = False
        failed_names: list[str] = []

        for aid in ready:
            uname = str(accts.get(aid, {}).get("username", f"#{aid}"))
            self._close_account_starting_instances(aid)
            self._set_toast(f"Rejoining {uname}…", self.IOS_AMBER)

            args: dict[str, Any] = {"favouriteId": fav_id, "accountIds": [aid]}
            if self.custom_fps is not None:
                args["fpsCap"] = clamp_roalt_fps(self.custom_fps)
            t0 = time.time()
            try:
                res = self.mcp.call_tool("launch_favourite", args)
            except Exception as exc:
                if "already running" in str(exc).lower():
                    try:
                        self.mcp.call_tool("cancel_batch", {})
                        time.sleep(1.5)
                        res = self.mcp.call_tool("launch_favourite", args)
                    except Exception as exc2:
                        failed_names.append(f"{uname} ({str(exc2)[:14]})")
                        continue
                else:
                    failed_names.append(f"{uname} ({str(exc)[:14]})")
                    continue

            pid = res.get("launch", {}).get("pid") if isinstance(res, dict) else None
            crashed = (pid and not self._watch_pid_alive(pid, seconds=6.5)) or self._recent_single_instance_crash(t0)
            if crashed:
                self._log(f"⚠ Launch crash on {uname} → Running --app repair…", "warn")
                self._set_toast(f"Launch bug on {uname} → Fixing…", self.IOS_AMBER)
                self._close_account_starting_instances(aid)
                if not auto_fixed:
                    self._act_fix_launch()
                    auto_fixed = True
                    time.sleep(1.2)
                self._set_toast(f"Retrying {uname}…", self.IOS_AMBER)
                t1 = time.time()
                try:
                    res2 = self.mcp.call_tool("launch_favourite", args)
                    pid2 = res2.get("launch", {}).get("pid") if isinstance(res2, dict) else None
                    if (not pid2 or self._watch_pid_alive(pid2, seconds=6.5)) and not self._recent_single_instance_crash(t1):
                        reconnected += 1
                    else:
                        failed_names.append(uname)
                except Exception:
                    failed_names.append(uname)
            else:
                reconnected += 1

        if reconnected > 0:
            suffix = " (auto-fixed!)" if auto_fixed else ""
            if locked:
                suffix += f" • {len(locked)} locked"
            return f"Reconnected {reconnected} in {fav_name}{suffix}"
        if failed_names:
            return f"Failed: {failed_names[0]}"
        return f"No accounts reconnected in {fav_name}"

    def _act_stop_team(self, fav_id: int, fav_name: str) -> str:
        mapped = set(self.team_accounts.get(str(fav_id), []))
        if not mapped:
            self.root.after(0, lambda: self._open_team_picker(fav_id, fav_name))
            return f"Launch {fav_name} once or pick (✎)"

        data = self.mcp.call_tool("status", {})
        insts = data[0].get("data", {}).get("instances", []) if (isinstance(data, list) and data) else self.instances
        closed, skipped = 0, 0
        for inst in insts:
            st = inst.get("state")
            if isinstance(st, dict):
                st = st.get("kind")
            if str(st).lower() not in ("ingame", "starting", "joining"):
                continue
            aid = inst.get("accountId")
            iid = inst.get("id") or inst.get("instanceId")
            if aid is not None and int(aid) in mapped and iid:
                try:
                    self.mcp.call_tool("close", {"id": iid, "force": True})
                    closed += 1
                except Exception:
                    skipped += 1
        if closed == 0 and skipped == 0:
            return f"No running clients in {fav_name}"
        extra = f" ({skipped} held)" if skipped else ""
        return f"Stopped {closed} in {fav_name}{extra}"

    def _act_stop_all(self) -> str:
        try:
            self.mcp.call_tool("close_all", {})
            return "Closed all clients"
        except Exception:
            data = self.mcp.call_tool("status", {})
            insts = data[0].get("data", {}).get("instances", []) if (isinstance(data, list) and data) else self.instances
            closed, skipped = 0, 0
            for inst in insts:
                st = inst.get("state")
                if isinstance(st, dict):
                    st = st.get("kind")
                iid = inst.get("id") or inst.get("instanceId")
                if str(st).lower() in ("ingame", "starting", "joining") and iid:
                    try:
                        self.mcp.call_tool("close", {"id": iid, "force": True})
                        closed += 1
                    except Exception:
                        skipped += 1
            return f"Closed {closed} ({skipped} held)"

    def _act_trim_cpu(self) -> str:
        cap = self.custom_cpu_cap if self.custom_cpu_cap is not None else 6
        return self._act_live_cpu_cap(cap)

    def _act_uncap_cpu(self) -> str:
        self.root.after(0, lambda: self.cpu_var.set("Off"))
        return self._act_live_cpu_cap(None)

    def _act_trim_all(self) -> str:
        pids = [p for _h, p, _t in self._collect_roblox_windows_detailed() if p]
        self._schedule_staggered_ram_trim(pids, initial_delay=0.1)
        return f"Freeing RAM ({len(pids)} clients, staggered)"

    def _act_afk_mode(self) -> str:
        # Smooth AFK optimization (ZERO hard CPU freeze!) — lifts Ultra cap/EcoQoS, trims RAM, enables Anti-AFK
        wins = self._collect_roblox_windows_detailed()
        k32 = ctypes.windll.kernel32
        for h, p, _t in wins:
            if not p:
                continue
            if h not in self._headless_hwnds:
                # Release any Ultra Job hard cap & IDLE+EcoQoS freeze, then set gentle BELOW_NORMAL priority
                self._headless_limiter.set_cap(p, None)
                _set_process_headless_perf(p, enable=False, trim_ram=False)
                try:
                    hp = k32.OpenProcess(0x0200, False, int(p))
                    if hp:
                        k32.SetPriorityClass(hp, 0x00004000)  # BELOW_NORMAL_PRIORITY_CLASS (smooth, saves CPU, never freezes!)
                        k32.CloseHandle(hp)
                except Exception:
                    pass

        insts = self._get_ingame_instances()
        ok = 0
        for inst in insts:
            iid = inst.get("id") or inst.get("instanceId")
            if not iid:
                continue
            try:
                # Lift RoALT's hard cpuCap & EcoQoS so visible alts stay responsive; keep periodic RAM trim
                self.mcp.call_tool("set_limits", {"id": iid, "limits": {"cpuCap": None, "eco": False, "trimEveryMin": 10}})
                # Disable RoALT native anti-AFK so it never pops/enlarges windows; SongzaALTS Anti-AFK handles it cleanly
                if inst.get("antiAfk"):
                    self.mcp.call_tool("set_anti_afk", {"id": iid, "enabled": False})
                ok += 1
            except Exception:
                pass

        if self.headless_enabled:
            self._act_headless_hide_all()
        else:
            try:
                self._act_tile(True)
            except Exception:
                pass
            self._schedule_staggered_ram_trim([p for _h, p, _t in wins], initial_delay=1.6)

        self.anti_afk_enabled = True
        self._save_settings()
        self._afk_due_ts.clear()
        self._next_keepalive_ts = time.monotonic() + 45.0
        total_w = len(wins)
        self.root.after(0, lambda: (
            self.afk_toggle.set_state(True),
            self.afk_sub.configure(text=f"Active • {total_w} clients • Next pulse 45s", fg=self.IOS_GREEN),
        ))
        return f"AFK Optimized (Smooth • {total_w} clients)"

    def _act_toggle_afk(self) -> str:
        target = not self.anti_afk_enabled
        # Keep RoALT native anti-AFK OFF while SongzaALTS handles Anti-AFK (prevents RoALT window resize flashes)
        ok, _ = self._for_each_ingame("set_anti_afk", lambda iid: {"id": iid, "enabled": False})
        self.anti_afk_enabled = target
        self._save_settings()
        if target:
            self._afk_due_ts.clear()
            self._next_keepalive_ts = time.monotonic() + 90.0
        self.root.after(0, lambda: (
            self.afk_toggle.set_state(target),
            self.afk_sub.configure(
                text="Active • Next check in 1m 30s" if target else "Off • Idle kick protection paused",
                fg=self.IOS_GREEN if target else self.MUTED,
            ),
        ))
        return f"Anti-AFK {'ON' if target else 'OFF'} ({ok} in-game)"

    # ==================== TRIPLE-GUARD ANTI-AFK ENGINE ====================

    def _get_last_input_tick(self) -> Optional[int]:
        try:
            class LASTINPUTINFO(ctypes.Structure):
                _fields_ = [("cbSize", wt.UINT), ("dwTime", wt.DWORD)]

            lii = LASTINPUTINFO()
            lii.cbSize = ctypes.sizeof(LASTINPUTINFO)
            if ctypes.windll.user32.GetLastInputInfo(ctypes.byref(lii)):
                return int(lii.dwTime) & 0xFFFFFFFF
        except Exception:
            pass
        return None

    def _get_user_idle_seconds(self) -> float:
        tick = self._get_last_input_tick()
        if tick is None:
            return 0.0
        try:
            now_ms = ctypes.windll.kernel32.GetTickCount() & 0xFFFFFFFF
            return ((now_ms - tick) & 0xFFFFFFFF) / 1000.0
        except Exception:
            return 0.0

    def _record_synthetic_input_tick(self) -> None:
        self._last_synth_tick = self._get_last_input_tick()
        self._last_synth_cursor = self._get_cursor_pos()

    def _is_user_idle_for_focus_sweep(self, threshold_s: float = 25.0) -> bool:
        """True if user is genuinely idle >= threshold_s, ignoring our own recent SendInput pulses."""
        tick = self._get_last_input_tick()
        if tick is None:
            return False
        now_ms = ctypes.windll.kernel32.GetTickCount() & 0xFFFFFFFF
        idle_s = ((now_ms - tick) & 0xFFFFFFFF) / 1000.0
        if idle_s >= threshold_s:
            self._user_was_idle = True
            return True
        if self._user_was_idle and self._last_synth_tick is not None:
            dt_fwd = (tick - self._last_synth_tick) & 0xFFFFFFFF
            dt_bwd = (self._last_synth_tick - tick) & 0xFFFFFFFF
            if min(dt_fwd, dt_bwd) <= 500:
                cx, cy = self._get_cursor_pos()
                if abs(cx - self._last_synth_cursor[0]) <= 14 and abs(cy - self._last_synth_cursor[1]) <= 14:
                    return True
        self._user_was_idle = False
        return False

    def _get_cursor_pos(self) -> tuple[int, int]:
        try:
            pt = wt.POINT()
            if ctypes.windll.user32.GetCursorPos(ctypes.byref(pt)):
                return (pt.x, pt.y)
        except Exception:
            pass
        return (0, 0)

    def _post_key_lparam(self, scan: int, extended: bool = False, keyup: bool = False) -> int:
        val = 1 | ((int(scan) & 0xFF) << 16)
        if extended:
            val |= (1 << 24)
        if keyup:
            val |= (1 << 30) | (1 << 31)
        return ctypes.c_long(val).value

    def _send_os_key_tap(self, vk: int, scan: int, hold_s: float = 0.16, extended: bool = False) -> bool:
        """Send a real OS-level keypress via SendInput and record tick so staggered idle detection stays accurate."""
        try:
            class KEYBDINPUT(ctypes.Structure):
                _fields_ = [
                    ("wVk", wt.WORD),
                    ("wScan", wt.WORD),
                    ("dwFlags", wt.DWORD),
                    ("time", wt.DWORD),
                    ("dwExtraInfo", ctypes.c_size_t),
                ]

            class _INPUT_UNION(ctypes.Union):
                _fields_ = [("ki", KEYBDINPUT), ("_pad", ctypes.c_byte * 32)]

            class INPUT(ctypes.Structure):
                _fields_ = [("type", wt.DWORD), ("u", _INPUT_UNION)]

            INPUT_KEYBOARD = 1
            KEYEVENTF_EXTENDEDKEY = 0x0001
            KEYEVENTF_KEYUP = 0x0002
            dn_flags = KEYEVENTF_EXTENDEDKEY if extended else 0
            up_flags = dn_flags | KEYEVENTF_KEYUP

            dn = INPUT(type=INPUT_KEYBOARD)
            dn.u.ki = KEYBDINPUT(wVk=int(vk), wScan=int(scan), dwFlags=dn_flags, time=0, dwExtraInfo=0)
            up = INPUT(type=INPUT_KEYBOARD)
            up.u.ki = KEYBDINPUT(wVk=int(vk), wScan=int(scan), dwFlags=up_flags, time=0, dwExtraInfo=0)

            u32 = ctypes.windll.user32
            if u32.SendInput(1, ctypes.byref(dn), ctypes.sizeof(INPUT)) != 1:
                return False
            time.sleep(hold_s)
            if u32.SendInput(1, ctypes.byref(up), ctypes.sizeof(INPUT)) != 1:
                return False
            self._record_synthetic_input_tick()
            return True
        except Exception:
            return False

    def _send_os_f13_tap(self, hold_s: float = 0.16) -> bool:
        """Send a real OS-level VK_F13 keypress via SendInput (harmless key, 100% resets Roblox idle)."""
        return self._send_os_key_tap(0x7C, 0x64, hold_s=hold_s, extended=False)

    def _force_focus_hwnd(self, hwnd: int, timeout_s: float = 0.22, allow_slow: bool = False) -> bool:
        """Reliably bring a non-minimized, non-hung Roblox window to foreground via AttachThreadInput."""
        u32 = ctypes.windll.user32
        k32 = ctypes.windll.kernel32
        if not u32.IsWindow(hwnd) or not u32.IsWindowVisible(hwnd) or u32.IsIconic(hwnd):
            return False
        if not allow_slow:
            try:
                if hasattr(u32, "IsHungAppWindow") and u32.IsHungAppWindow(hwnd):
                    return False
            except Exception:
                pass

        cur_tid = k32.GetCurrentThreadId()
        fg_hwnd = u32.GetForegroundWindow()
        fg_tid = u32.GetWindowThreadProcessId(fg_hwnd, None) if fg_hwnd else 0
        tgt_tid = u32.GetWindowThreadProcessId(hwnd, None)

        attached_fg = False
        attached_tgt = False
        try:
            if fg_tid and fg_tid != cur_tid:
                attached_fg = bool(u32.AttachThreadInput(cur_tid, fg_tid, True))
            if tgt_tid and tgt_tid != cur_tid:
                attached_tgt = bool(u32.AttachThreadInput(cur_tid, tgt_tid, True))

            u32.BringWindowToTop(hwnd)
            u32.SetForegroundWindow(hwnd)
            deadline = time.monotonic() + timeout_s
            while time.monotonic() < deadline:
                if u32.GetForegroundWindow() == hwnd:
                    return True
                time.sleep(0.025)
                u32.SetForegroundWindow(hwnd)
            return u32.GetForegroundWindow() == hwnd
        except Exception:
            return False
        finally:
            if attached_tgt:
                try:
                    u32.AttachThreadInput(cur_tid, tgt_tid, False)
                except Exception:
                    pass
            if attached_fg:
                try:
                    u32.AttachThreadInput(cur_tid, fg_tid, False)
                except Exception:
                    pass

    def _calc_afk_timings(self) -> tuple[float, float, float, float]:
        """Auto-scale Anti-AFK key hold & focus grace based on configured FPS cap (supports 1-2 FPS!)."""
        fps = int(self.custom_fps or 0)
        if 1 <= fps <= 2:
            # 1-2 FPS = 500-1000ms per frame -> hold 520ms so key spans a real render frame!
            return (0.52, 0.14, 0.55, 0.35)
        if fps == 3:
            # 3 FPS = 333ms per frame
            return (0.38, 0.12, 0.40, 0.30)
        if 4 <= fps <= 9:
            # 4-9 FPS = 111-250ms per frame
            return (0.26, 0.10, 0.28, 0.26)
        # 10+ FPS or Uncapped (0)
        return (0.14, 0.10, 0.18, 0.22)

    def _headless_batch_offscreen_pulse(self, batch: list[tuple[int, int]]) -> int:
        """Batched zero-focus-steal wakeup & 2x PostMessageW pulse for up to 10+ hidden (SW_HIDE) Roblox windows at once.
        Scales effortlessly to 30-70+ headless accounts (~9s total for 70 accounts, zero focus steal, zero screen flash)."""
        if not batch:
            return 0
        u32 = ctypes.windll.user32

        class RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

        post = u32.PostMessageW
        post.argtypes = [wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM]
        post.restype = wt.BOOL

        WM_MOUSEMOVE = 0x0200
        WM_KEYDOWN = 0x0100
        WM_KEYUP = 0x0101
        VK_F13 = 0x7C
        lp_f13_dn = ctypes.c_long(1 | (0x64 << 16)).value
        lp_f13_up = ctypes.c_long(1 | (0x64 << 16) | (1 << 30) | (1 << 31)).value
        lp_r_dn = ctypes.c_long(1 | (0x4D << 16) | (1 << 24)).value
        lp_r_up = ctypes.c_long(1 | (0x4D << 16) | (1 << 24) | (1 << 30) | (1 << 31)).value
        lp_l_dn = ctypes.c_long(1 | (0x4B << 16) | (1 << 24)).value
        lp_l_up = ctypes.c_long(1 | (0x4B << 16) | (1 << 24) | (1 << 30) | (1 << 31)).value

        _f13_h, _cf_h, sil_hold, _fto = self._calc_afk_timings()
        vx = u32.GetSystemMetrics(76)  # SM_XVIRTUALSCREEN
        vw = u32.GetSystemMetrics(78) or u32.GetSystemMetrics(0)  # SM_CXVIRTUALSCREEN
        off_x = vx + vw + 80

        # Track each awakened window: (hwnd, pid, was_hidden, orig_rect, cx, cy)
        cap_pct = self._headless_target_cpu_cap()
        active: list[tuple[int, int, bool, Optional[tuple[int, int, int, int]], int, int]] = []
        with self._headless_pulse_lock:
            try:
                for hwnd, pid in batch:
                    if self._keepalive_stop_evt.is_set() or not u32.IsWindow(hwnd):
                        continue
                    was_hidden = not u32.IsWindowVisible(hwnd)
                    orig_rect = self._headless_saved_rects.get(hwnd)
                    if was_hidden:
                        if pid:
                            self._headless_limiter.set_cap(pid, None)
                            _set_process_headless_perf(pid, enable=False, trim_ram=False)
                        # Keep current compact size when pulsing — NEVER enlarge the window!
                        rc = RECT()
                        cur_w, cur_h = 260, 220
                        if u32.GetWindowRect(hwnd, ctypes.byref(rc)):
                            rw, rh = rc.right - rc.left, rc.bottom - rc.top
                            if rw >= 140 and rh >= 100:
                                cur_w, cur_h = rw, rh
                        oy = 40
                        _set_window_normal_rect(hwnd, off_x, oy, cur_w, cur_h)
                        u32.ShowWindow(hwnd, 4)  # SW_SHOWNOACTIVATE (zero resize, zero focus steal!)
                    crect = wt.RECT()
                    cx, cy = 80, 60
                    if u32.GetClientRect(hwnd, ctypes.byref(crect)):
                        cx = max(20, (crect.right - crect.left) // 2)
                        cy = max(20, (crect.bottom - crect.top) // 2)
                    active.append((hwnd, pid, was_hidden, orig_rect, cx, cy))

                if not active:
                    return 0

                # Wait ONCE (350ms) so minimized/<2 FPS headless clients wake out of sleep and tick real frames!
                time.sleep(0.35)

                # For woken headless windows, enforce >=450ms key hold regardless of custom_fps so multiple frames register input!
                hl_hold = max(sil_hold, 0.45)
                ok_map = {h: True for h, *_ in active}
                if self.human_afk_enabled:
                    for hwnd, _p, _wh, _or, cx, cy in active:
                        if self._keepalive_stop_evt.is_set():
                            break
                        seq = self._afk_pulse_seq.get(hwnd, 0)
                        plan = build_human_afk_plan(hwnd, seq, min_hold_s=hl_hold, session_salt=self._afk_session_salt)
                        for dx, dy in plan["mouse_offsets"]:
                            mx = max(8, cx + dx)
                            my = max(8, cy + dy)
                            ok_map[hwnd] = bool(post(hwnd, WM_MOUSEMOVE, 0, ((my & 0xFFFF) << 16) | (mx & 0xFFFF))) and ok_map[hwnd]
                        f_vk, f_sc, f_ext, f_hold = plan["f13"]
                        ok_map[hwnd] = bool(post(hwnd, WM_KEYDOWN, f_vk, self._post_key_lparam(f_sc, f_ext, False))) and ok_map[hwnd]
                        time.sleep(max(hl_hold, f_hold))
                        ok_map[hwnd] = bool(post(hwnd, WM_KEYUP, f_vk, self._post_key_lparam(f_sc, f_ext, True))) and ok_map[hwnd]
                        for vk, sc, ext, hold_s, pause_s in plan["steps"]:
                            if self._keepalive_stop_evt.is_set():
                                break
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYDOWN, vk, self._post_key_lparam(sc, ext, False))) and ok_map[hwnd]
                            time.sleep(hold_s)
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYUP, vk, self._post_key_lparam(sc, ext, True))) and ok_map[hwnd]
                            time.sleep(pause_s)
                else:
                    for wave in range(2):
                        if self._keepalive_stop_evt.is_set():
                            break
                        hold = hl_hold if wave == 0 else min(0.25, hl_hold)
                        for hwnd, _p, _wh, _or, cx, cy in active:
                            ok_map[hwnd] = bool(post(hwnd, WM_MOUSEMOVE, 0, (cy << 16) | ((cx + wave) & 0xFFFF))) and ok_map[hwnd]
                            ok_map[hwnd] = bool(post(hwnd, WM_MOUSEMOVE, 0, (cy << 16) | ((cx + 2 + wave) & 0xFFFF))) and ok_map[hwnd]
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYDOWN, VK_F13, lp_f13_dn)) and ok_map[hwnd]
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYDOWN, 0x27, lp_r_dn)) and ok_map[hwnd]
                        time.sleep(hold)
                        for hwnd, *_ in active:
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYUP, 0x27, lp_r_up)) and ok_map[hwnd]
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYUP, VK_F13, lp_f13_up)) and ok_map[hwnd]
                        time.sleep(0.045)
                        for hwnd, *_ in active:
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYDOWN, 0x25, lp_l_dn)) and ok_map[hwnd]
                        time.sleep(hold)
                        for hwnd, *_ in active:
                            ok_map[hwnd] = bool(post(hwnd, WM_KEYUP, 0x25, lp_l_up)) and ok_map[hwnd]
                        if wave == 0:
                            time.sleep(0.045)

                now_m = time.monotonic()
                hits = 0
                for hwnd, *_ in active:
                    if ok_map.get(hwnd):
                        self._headless_last_wake_ts[hwnd] = now_m
                        hits += 1
                return hits
            except Exception:
                return 0
            finally:
                use_min = (self.headless_mode == "ultra")
                rehide_list: list[tuple[int, int, Optional[tuple[int, int, int, int]]]] = []
                for hwnd, pid, was_hidden, orig_rect, _cx, _cy in active:
                    still_headless = (
                        hwnd in self._headless_hwnds
                        or (self.headless_enabled and hwnd not in self._headless_manual_shown)
                    )
                    if still_headless and hwnd in self._headless_cloaked:
                        # Fast / Turbo off-screen cloaked window: keep WS_VISIBLE=1 off-screen so banner pulls never pause!
                        try:
                            self._apply_headless_perf_for_mode(pid)
                        except Exception:
                            pass
                    elif was_hidden and still_headless:
                        try:
                            self._apply_headless_perf_for_mode(pid)
                            if use_min:
                                u32.ShowWindow(hwnd, 6)  # SW_MINIMIZE first -> native Roblox render throttle!
                            rehide_list.append((hwnd, pid, orig_rect))
                        except Exception:
                            pass
                if rehide_list:
                    if use_min:
                        time.sleep(0.05)
                    for hwnd, _pid, orig_rect in rehide_list:
                        try:
                            u32.ShowWindow(hwnd, 0)  # SW_HIDE
                            saved = self._headless_saved_rects.get(hwnd) or orig_rect
                            if saved:
                                _set_window_normal_rect(hwnd, saved[0], saved[1], saved[2], saved[3])
                        except Exception:
                            pass

    def _headless_offscreen_wake_pulse(self, hwnd: int, pid: int = 0) -> bool:
        return self._headless_batch_offscreen_pulse([(hwnd, pid)]) == 1

    def _real_f13_pulse_hwnd(self, hwnd: int, pid: int = 0) -> bool:
        """Bring window into focus briefly and send FPS-adaptive 2x real OS VK_F13 pulses.
        Supports Headless (SW_MINIMIZE+SW_HIDE) & capped windows via brief cap lift + wake + minimized re-hide."""
        u32 = ctypes.windll.user32
        if not u32.IsWindow(hwnd):
            return False
        f13_hold, confirm_hold, _sil_hold, focus_to = self._calc_afk_timings()
        cap_pct = self._headless_target_cpu_cap()
        with self._headless_pulse_lock:
            self._pulsing_hwnd = hwnd
            was_hidden = (not u32.IsWindowVisible(hwnd)) or bool(u32.IsIconic(hwnd))
            is_hl = was_hidden or (hwnd in self._headless_hwnds)
            lifted_perf = False
            # Capture exact current position & size BEFORE pulsing so Anti-AFK NEVER enlarges or resizes the window!
            pre_rect: Optional[tuple[int, int, int, int]] = None
            if not was_hidden:
                rc_pre = wt.RECT()
                if u32.GetWindowRect(hwnd, ctypes.byref(rc_pre)):
                    pw, ph = rc_pre.right - rc_pre.left, rc_pre.bottom - rc_pre.top
                    if pw >= 120 and ph >= 90:
                        pre_rect = (rc_pre.left, rc_pre.top, pw, ph)
            try:
                if is_hl and pid:
                    self._headless_limiter.set_cap(pid, None)
                    _set_process_headless_perf(pid, enable=False, trim_ram=False)
                    lifted_perf = True
                if was_hidden:
                    # Preserve tiled/saved compact size instead of letting SW_RESTORE blow the window up to 816x638!
                    keep_rc = self._last_tile_layout.get(hwnd) or self._headless_saved_rects.get(hwnd)
                    if keep_rc:
                        _set_window_normal_rect(hwnd, keep_rc[0], keep_rc[1], keep_rc[2], keep_rc[3], preserve_show=False)
                    u32.ShowWindow(hwnd, 4 if not u32.IsIconic(hwnd) else 9)
                    if keep_rc:
                        u32.SetWindowPos(hwnd, 0, keep_rc[0], keep_rc[1], keep_rc[2], keep_rc[3], 0x0004 | 0x0010 | 0x0400)
                    u32.PostMessageW(hwnd, 0x0000, 0, 0)  # WM_NULL pump nudge
                    time.sleep(0.32)
                if not self._force_focus_hwnd(hwnd, timeout_s=max(focus_to, 0.30 if is_hl else focus_to), allow_slow=is_hl):
                    return False
                # If Roblox tried to auto-enlarge on focus, immediately pin back to its exact current size!
                if pre_rect:
                    rc_now = wt.RECT()
                    if u32.GetWindowRect(hwnd, ctypes.byref(rc_now)):
                        if abs((rc_now.right - rc_now.left) - pre_rect[2]) > 4 or abs((rc_now.bottom - rc_now.top) - pre_rect[3]) > 4:
                            u32.SetWindowPos(hwnd, 0, pre_rect[0], pre_rect[1], pre_rect[2], pre_rect[3], 0x0004 | 0x0010 | 0x0400)
                time.sleep(0.04)
                eff_hold1 = max(f13_hold, 0.45) if is_hl else f13_hold
                eff_hold2 = max(confirm_hold, 0.18) if is_hl else confirm_hold
                if self.human_afk_enabled:
                    seq = self._afk_pulse_seq.get(hwnd, 0)
                    plan = build_human_afk_plan(hwnd, seq, min_hold_s=eff_hold1, session_salt=self._afk_session_salt)
                    ok_all = True
                    for vk, sc, ext, hold_s, pause_s in plan["steps"]:
                        ok_all = self._send_os_key_tap(vk, sc, hold_s=hold_s, extended=ext) and ok_all
                        time.sleep(pause_s)
                    f_vk, f_sc, f_ext, f_hold = plan["f13"]
                    ok_all = self._send_os_key_tap(f_vk, f_sc, hold_s=max(eff_hold2, f_hold), extended=f_ext) and ok_all
                    if ok_all:
                        self._headless_last_wake_ts[hwnd] = time.monotonic()
                    return ok_all
                ok1 = self._send_os_f13_tap(hold_s=eff_hold1)
                time.sleep(0.05)
                ok2 = self._send_os_f13_tap(hold_s=eff_hold2)
                if ok1 and ok2:
                    self._headless_last_wake_ts[hwnd] = time.monotonic()
                return ok1 and ok2
            finally:
                try:
                    still_headless = (
                        hwnd in self._headless_hwnds
                        or (self.headless_enabled and hwnd not in self._headless_manual_shown)
                    )
                    if still_headless and hwnd in self._headless_cloaked:
                        self._apply_headless_perf_for_mode(pid)
                    elif was_hidden and still_headless:
                        self._apply_headless_perf_for_mode(pid)
                        if self.headless_mode == "ultra":
                            u32.ShowWindow(hwnd, 6)  # SW_MINIMIZE -> native Roblox throttle
                            time.sleep(0.04)
                        u32.ShowWindow(hwnd, 0)  # SW_HIDE
                    elif lifted_perf and pid and self.custom_cpu_cap is None:
                        _set_process_headless_perf(pid, enable=False, trim_ram=False)
                    if pre_rect and not still_headless:
                        rc_end = wt.RECT()
                        if u32.GetWindowRect(hwnd, ctypes.byref(rc_end)):
                            if abs((rc_end.right - rc_end.left) - pre_rect[2]) > 4 or abs((rc_end.bottom - rc_end.top) - pre_rect[3]) > 4:
                                u32.SetWindowPos(hwnd, 0, pre_rect[0], pre_rect[1], pre_rect[2], pre_rect[3], 0x0004 | 0x0010 | 0x0400)
                except Exception:
                    pass
                self._pulsing_hwnd = None

    def _pulse_single_hwnd(self, hwnd: int) -> bool:
        """Send a 2x silent, FPS-adaptive frame-spanning background pulse to one Roblox window (zero focus steal)."""
        try:
            u32 = ctypes.windll.user32
            if not u32.IsWindow(hwnd):
                return False
            # Never interfere if the user is actively focused on this Roblox window
            if u32.GetForegroundWindow() == hwnd:
                return True

            post = u32.PostMessageW
            post.argtypes = [wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM]
            post.restype = wt.BOOL

            WM_MOUSEMOVE = 0x0200
            WM_KEYDOWN = 0x0100
            WM_KEYUP = 0x0101
            VK_F13 = 0x7C

            rect = wt.RECT()
            cx, cy = 80, 60
            if u32.GetClientRect(hwnd, ctypes.byref(rect)):
                cx = max(20, (rect.right - rect.left) // 2)
                cy = max(20, (rect.bottom - rect.top) // 2)

            # Signed c_long conversion prevents bit-31 ctypes LPARAM overflow on 64-bit Windows
            lp_f13_dn = ctypes.c_long(1 | (0x64 << 16)).value
            lp_f13_up = ctypes.c_long(1 | (0x64 << 16) | (1 << 30) | (1 << 31)).value
            lp_r_dn = ctypes.c_long(1 | (0x4D << 16) | (1 << 24)).value
            lp_r_up = ctypes.c_long(1 | (0x4D << 16) | (1 << 24) | (1 << 30) | (1 << 31)).value
            lp_l_dn = ctypes.c_long(1 | (0x4B << 16) | (1 << 24)).value
            lp_l_up = ctypes.c_long(1 | (0x4B << 16) | (1 << 24) | (1 << 30) | (1 << 31)).value

            _f13_h, _cf_h, sil_hold, _fto = self._calc_afk_timings()
            ok_all = True
            if self.human_afk_enabled:
                seq = self._afk_pulse_seq.get(hwnd, 0)
                plan = build_human_afk_plan(hwnd, seq, min_hold_s=sil_hold, session_salt=self._afk_session_salt)
                for dx, dy in plan["mouse_offsets"]:
                    mx = max(8, cx + dx)
                    my = max(8, cy + dy)
                    ok_all = bool(post(hwnd, WM_MOUSEMOVE, 0, ((my & 0xFFFF) << 16) | (mx & 0xFFFF))) and ok_all
                    time.sleep(0.025)
                f_vk, f_sc, f_ext, f_hold = plan["f13"]
                ok_all = bool(post(hwnd, WM_KEYDOWN, f_vk, self._post_key_lparam(f_sc, f_ext, False))) and ok_all
                time.sleep(f_hold)
                ok_all = bool(post(hwnd, WM_KEYUP, f_vk, self._post_key_lparam(f_sc, f_ext, True))) and ok_all
                for vk, sc, ext, hold_s, pause_s in plan["steps"]:
                    ok_all = bool(post(hwnd, WM_KEYDOWN, vk, self._post_key_lparam(sc, ext, False))) and ok_all
                    time.sleep(hold_s)
                    ok_all = bool(post(hwnd, WM_KEYUP, vk, self._post_key_lparam(sc, ext, True))) and ok_all
                    time.sleep(pause_s)
                return ok_all
            for wave in range(2):
                hold = sil_hold if wave == 0 else min(0.22, sil_hold)
                ok_all = bool(post(hwnd, WM_MOUSEMOVE, 0, (cy << 16) | ((cx + wave) & 0xFFFF))) and ok_all
                ok_all = bool(post(hwnd, WM_MOUSEMOVE, 0, (cy << 16) | ((cx + 2 + wave) & 0xFFFF))) and ok_all
                ok_all = bool(post(hwnd, WM_KEYDOWN, VK_F13, lp_f13_dn)) and ok_all
                ok_all = bool(post(hwnd, WM_KEYDOWN, 0x27, lp_r_dn)) and ok_all
                time.sleep(hold)
                ok_all = bool(post(hwnd, WM_KEYUP, 0x27, lp_r_up)) and ok_all
                ok_all = bool(post(hwnd, WM_KEYUP, VK_F13, lp_f13_up)) and ok_all
                time.sleep(0.045)
                ok_all = bool(post(hwnd, WM_KEYDOWN, 0x25, lp_l_dn)) and ok_all
                time.sleep(hold)
                ok_all = bool(post(hwnd, WM_KEYUP, 0x25, lp_l_up)) and ok_all
                if wave == 0:
                    time.sleep(0.045)
            return ok_all
        except Exception:
            return False

    def _pulse_all_roblox_windows(
        self,
        stagger_s: float = 0.6,
        allow_focus_sweep: bool = False,
        target_wins: Optional[list[tuple[int, int, str]]] = None,
    ) -> tuple[int, int, str]:
        wins = list(target_wins) if target_wins is not None else self._collect_roblox_windows_detailed()
        total = len(wins)
        if total == 0:
            if target_wins is None:
                self._last_pulse_count = 0
            return (0, 0, "none")
        if self.human_afk_enabled and total > 1:
            random.shuffle(wins)

        u32 = ctypes.windll.user32
        orig_fg = u32.GetForegroundWindow()
        start_cursor = self._get_cursor_pos()

        # Use Real OS F13 Sweep when user is AFK (>=25s idle) or explicitly triggered; NEVER abort on 1 failed window!
        do_real = allow_focus_sweep
        real_hits = 0
        silent_hits = 0
        headless_cnt = 0
        retry_items: list[tuple[int, int]] = []
        pending_headless_silent: list[tuple[int, int]] = []

        # Auto-scale stagger so even 30-70+ accounts finish cleanly well inside every 4-minute keepalive cycle
        if stagger_s <= 0:
            eff_stagger = 0.0
        elif total >= 25:
            eff_stagger = 0.03
        else:
            eff_stagger = min(stagger_s, max(0.04, 18.0 / max(1, total)))

        for idx, (hwnd, pid, _title) in enumerate(wins):
            if self._keepalive_stop_evt.is_set():
                break

            # If user moves mouse mid-sweep, immediately yield focus & switch remaining windows to zero-focus-steal mode
            if do_real and idx > 0:
                cur_pos = self._get_cursor_pos()
                if abs(cur_pos[0] - start_cursor[0]) > 14 or abs(cur_pos[1] - start_cursor[1]) > 14:
                    do_real = False
                    if orig_fg and u32.IsWindow(orig_fg):
                        self._force_focus_hwnd(orig_fg, timeout_s=0.12)

            is_hidden = (not u32.IsWindowVisible(hwnd)) or bool(u32.IsIconic(hwnd)) or (hwnd in self._headless_hwnds)
            if is_hidden:
                headless_cnt += 1

            if do_real:
                if self._real_f13_pulse_hwnd(hwnd, pid):
                    real_hits += 1
                else:
                    if is_hidden or (u32.IsWindowVisible(hwnd) and not u32.IsIconic(hwnd)):
                        retry_items.append((hwnd, pid))
                    elif self._pulse_single_hwnd(hwnd):
                        silent_hits += 1
                if idx < total - 1 and eff_stagger > 0:
                    if self._keepalive_stop_evt.wait(eff_stagger):
                        break
            else:
                if is_hidden:
                    pending_headless_silent.append((hwnd, pid))
                else:
                    if self._pulse_single_hwnd(hwnd):
                        silent_hits += 1
                    if idx < total - 1 and eff_stagger > 0:
                        if self._keepalive_stop_evt.wait(eff_stagger):
                            break

        # Pass 2 retry for any low-CPU (1-2%) visible/headless windows that were briefly busy on Pass 1
        for hwnd, pid in retry_items:
            if self._keepalive_stop_evt.is_set():
                break
            if do_real:
                cur_pos = self._get_cursor_pos()
                if abs(cur_pos[0] - start_cursor[0]) > 14 or abs(cur_pos[1] - start_cursor[1]) > 14:
                    do_real = False
            is_hidden = (not u32.IsWindowVisible(hwnd)) or bool(u32.IsIconic(hwnd)) or (hwnd in self._headless_hwnds)
            if do_real and self._real_f13_pulse_hwnd(hwnd, pid):
                real_hits += 1
            elif is_hidden:
                pending_headless_silent.append((hwnd, pid))
            elif self._pulse_single_hwnd(hwnd):
                silent_hits += 1

        # Batched zero-focus-steal off-screen pump-wake for ALL headless windows in silent/fallback mode (10 per batch -> ~9s for 70 alts!)
        if pending_headless_silent and not self._keepalive_stop_evt.is_set():
            BATCH_SIZE = 10
            for start in range(0, len(pending_headless_silent), BATCH_SIZE):
                if self._keepalive_stop_evt.is_set():
                    break
                chunk = pending_headless_silent[start : start + BATCH_SIZE]
                silent_hits += self._headless_batch_offscreen_pulse(chunk)

        # Restore previous foreground window cleanly after real sweep
        if allow_focus_sweep and orig_fg and u32.IsWindow(orig_fg):
            self._force_focus_hwnd(orig_fg, timeout_s=0.18)

        total_hits = real_hits + silent_hits
        self._last_pulse_count = total_hits
        hl_tag = f" {headless_cnt}hl" if headless_cnt else ""
        if real_hits == total:
            mode_lbl = f"F13✓{hl_tag}"
        elif real_hits > 0:
            mode_lbl = f"F13:{real_hits}+Sil:{silent_hits}{hl_tag}"
        else:
            mode_lbl = f"Sil-Wake{hl_tag}" if pending_headless_silent else "Silent"
        return (total_hits, total, mode_lbl)

    def _sync_staggered_afk_schedule(self, wins: list[tuple[int, int, str]], now: float, min_lead_s: float = 35.0) -> None:
        live_hwnds = {h for h, _p, _t in wins}
        for stale in list(self._afk_due_ts.keys()):
            if stale not in live_hwnds:
                self._afk_due_ts.pop(stale, None)
                self._afk_pulse_seq.pop(stale, None)
        total = len(wins)
        for h, _p, _t in wins:
            if h not in self._afk_due_ts:
                seq = self._afk_pulse_seq.get(h, 0)
                self._afk_due_ts[h] = schedule_distinct_due_ts(
                    h, seq, now, self._afk_due_ts,
                    initial=True, total_windows=total,
                    min_lead_s=min_lead_s, base_s=float(self._keepalive_interval_s),
                )
        if self._afk_due_ts:
            self._next_keepalive_ts = min(self._afk_due_ts.values())

    def _act_pulse_now(self) -> str:
        wins = self._collect_roblox_windows_detailed()
        hit, total, mode_lbl = self._pulse_all_roblox_windows(stagger_s=0.12, allow_focus_sweep=True, target_wins=wins)
        now = time.monotonic()
        if self.human_afk_enabled and wins:
            self._afk_due_ts.clear()
            for h, _p, _t in wins:
                self._afk_pulse_seq[h] = self._afk_pulse_seq.get(h, 0) + 1
            self._sync_staggered_afk_schedule(wins, now, min_lead_s=60.0)
        else:
            self._next_keepalive_ts = now + self._keepalive_interval_s
        mode_tag = f"Human/{mode_lbl}" if self.human_afk_enabled else mode_lbl
        self._log(f"Anti-AFK manual pulse: {hit}/{total} clients refreshed ({mode_tag})", "ok" if hit == total else "warn")
        return f"Anti-AFK refreshed {hit}/{total} clients"

    def _start_keepalive_thread(self) -> None:
        def loop():
            while not self._keepalive_stop_evt.is_set():
                if self._keepalive_stop_evt.wait(5.0):
                    break
                if not self.anti_afk_enabled:
                    continue
                now = time.monotonic()
                if self.human_afk_enabled:
                    wins = self._collect_roblox_windows_detailed()
                    if not wins:
                        self._afk_due_ts.clear()
                        self._next_keepalive_ts = now + 60.0
                        continue
                    self._sync_staggered_afk_schedule(wins, now, min_lead_s=35.0)
                    due_wins = [(h, p, t) for (h, p, t) in wins if self._afk_due_ts.get(h, now + 999.0) <= now]
                    if not due_wins:
                        continue
                    use_real_f13 = self._is_user_idle_for_focus_sweep(25.0)
                    lbl = "Human OS" if use_real_f13 else "Human Silent"
                    self.root.after(0, lambda n=len(due_wins), tot=len(wins), l=lbl: self.afk_sub.configure(text=f"{l} • {n}/{tot} due…", fg=self.IOS_SKY))
                    hit, total, mode_lbl = self._pulse_all_roblox_windows(
                        stagger_s=0.18 if use_real_f13 else 0.35,
                        allow_focus_sweep=use_real_f13,
                        target_wins=due_wins,
                    )
                    done_now = time.monotonic()
                    for h, _p, _t in due_wins:
                        seq = self._afk_pulse_seq.get(h, 0) + 1
                        self._afk_pulse_seq[h] = seq
                        self._afk_due_ts[h] = schedule_distinct_due_ts(
                            h, seq, done_now, self._afk_due_ts,
                            initial=False, total_windows=len(wins),
                            min_lead_s=35.0, base_s=float(self._keepalive_interval_s),
                        )
                    self._last_pulse_count = len(self._afk_due_ts)
                    if self._afk_due_ts:
                        self._next_keepalive_ts = min(self._afk_due_ts.values())
                    if total > 0:
                        tag = "ok" if hit == total else "warn"
                        extra = "" if use_real_f13 else " (silent)"
                        self._log(f"Human AFK: {hit}/{total} due client(s) refreshed [{mode_lbl}]{extra}", tag)
                    continue

                if now < self._next_keepalive_ts:
                    continue
                wins_simple = self._collect_roblox_windows()
                if not wins_simple:
                    self._next_keepalive_ts = now + 120.0
                    continue
                # True OS F13 sweep automatically runs when user is idle >= 25s (guaranteed Roblox idle reset!)
                idle_s = self._get_user_idle_seconds()
                use_real_f13 = idle_s >= 25.0
                lbl = "F13 Sweeping" if use_real_f13 else "Silent Pulsing"
                self.root.after(0, lambda n=len(wins_simple), l=lbl: self.afk_sub.configure(text=f"{l} {n} windows…", fg=self.IOS_SKY))
                hit, total, mode_lbl = self._pulse_all_roblox_windows(
                    stagger_s=0.12 if use_real_f13 else 0.4,
                    allow_focus_sweep=use_real_f13,
                )
                self._next_keepalive_ts = time.monotonic() + self._keepalive_interval_s
                if total > 0:
                    tag = "ok" if hit == total else "warn"
                    extra = "" if use_real_f13 else " (silent mode while PC is in use)"
                    self._log(f"Anti-AFK pulse: {hit}/{total} clients active [{mode_lbl}]{extra}", tag)

        threading.Thread(target=loop, daemon=True).start()

    def _update_afk_countdown_ui(self) -> None:
        try:
            if self.anti_afk_enabled:
                rem = max(0, int(self._next_keepalive_ts - time.monotonic()))
                m, s = divmod(rem, 60)
                if self.human_afk_enabled:
                    tracked = len(self._afk_due_ts)
                    if tracked > 0:
                        txt = f"Human • Next alt in {m}m {s:02d}s ({tracked} alts)"
                    else:
                        txt = f"Human • Next check in {m}m {s:02d}s"
                elif self._last_pulse_count > 0:
                    txt = f"Active • Next check in {m}m {s:02d}s ({self._last_pulse_count} ok)"
                else:
                    txt = f"Active • Next check in {m}m {s:02d}s"
                self.afk_sub.configure(text=txt, fg=self.IOS_GREEN)
            else:
                self.afk_sub.configure(text="Off • Idle kick protection paused", fg=self.MUTED)
        except Exception:
            pass
        finally:
            self.root.after(5000, self._update_afk_countdown_ui)

    def _find_active_roblox_exe(self) -> str:
        try:
            import winreg
            for root_key, sub in (
                (winreg.HKEY_CURRENT_USER, r"Software\Classes\roblox-player\shell\open\command"),
                (winreg.HKEY_CLASSES_ROOT, r"roblox-player\shell\open\command"),
            ):
                try:
                    with winreg.OpenKey(root_key, sub) as k:
                        val, _ = winreg.QueryValueEx(k, "")
                        m = re.search(r'"([^"]*RobloxPlayerBeta\.exe)"', str(val), re.IGNORECASE)
                        if m and os.path.exists(m.group(1)):
                            return m.group(1)
                except Exception:
                    pass
        except Exception:
            pass
        try:
            out = subprocess.check_output(
                ["powershell", "-NoProfile", "-Command", "(Get-Process RobloxPlayerBeta -EA SilentlyContinue | Select-Object -First 1).Path"],
                text=True, creationflags=CREATE_NO_WINDOW, timeout=3,
            ).strip()
            if out and os.path.exists(out):
                return out
        except Exception:
            pass
        versions_dir = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Roblox", "Versions")
        exes = glob.glob(os.path.join(versions_dir, "version-*", "RobloxPlayerBeta.exe"))
        if not exes:
            raise RuntimeError("RobloxPlayerBeta.exe not found")
        exes.sort(key=lambda p: os.path.getmtime(os.path.dirname(p)), reverse=True)
        return exes[0]

    def _act_fix_launch(self) -> str:
        exe = self._find_active_roblox_exe()
        # 1. Cancel any stuck RoALT batch first
        try:
            self.mcp.call_tool("cancel_batch", {})
        except Exception:
            pass
        # 2. Remove Roblox's broken --launch-to-tray startup key that triggers SingleInstanceGuard(146)
        try:
            import winreg
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_PATH, 0, winreg.KEY_SET_VALUE) as k:
                try:
                    winreg.DeleteValue(k, "RobloxPlayerBeta")
                except FileNotFoundError:
                    pass
        except Exception:
            pass
        # 3. Close any stuck 'starting' instances in RoALT
        try:
            data = self.mcp.call_tool("status", {})
            if isinstance(data, list) and data:
                for inst in data[0].get("data", {}).get("instances", []):
                    st = inst.get("state")
                    if isinstance(st, dict):
                        st = st.get("kind")
                    if str(st).lower() == "starting":
                        iid = inst.get("id") or inst.get("instanceId")
                        if iid:
                            try:
                                self.mcp.call_tool("close", {"id": iid, "force": True})
                            except Exception:
                                pass
        except Exception:
            pass

        # 4. Run active RobloxPlayerBeta.exe --app for 7s to clear SingleInstanceGuard / TrayMode state
        proc = subprocess.Popen([exe, "--app"])
        try:
            time.sleep(7)
        finally:
            # Try clean WM_CLOSE on the --app window first, then terminate/kill
            try:
                u32 = ctypes.windll.user32
                WNDENUMPROC = ctypes.WINFUNCTYPE(ctypes.c_bool, wt.HWND, wt.LPARAM)
                def _close_pid_win(hwnd, _):
                    p = wt.DWORD()
                    u32.GetWindowThreadProcessId(hwnd, ctypes.byref(p))
                    if p.value == proc.pid:
                        u32.PostMessageW(hwnd, 0x0010, 0, 0)  # WM_CLOSE
                    return True
                u32.EnumWindows(WNDENUMPROC(_close_pid_win), 0)
                proc.wait(timeout=2.5)
            except Exception:
                try:
                    proc.terminate()
                    proc.wait(timeout=2.5)
                except Exception:
                    try:
                        proc.kill()
                    except Exception:
                        pass
        ver = os.path.basename(os.path.dirname(exe))
        return f"Fixed ({ver[:14]})! Ready"

    def _act_autofix_all(self, auto_mode: bool = False) -> str:
        prefix = "[Auto-Heal]" if auto_mode else "[Fix All]"
        self._log(f"{prefix} Scanning instances, teams & RoALT…", "info")
        if not auto_mode:
            try:
                self.mcp.call_tool("cancel_batch", {})
            except Exception:
                pass

        data = self.mcp.call_tool("status", {})
        if not (isinstance(data, list) and data):
            raise RuntimeError("Could not read RoALT status")
        snap = data[0].get("data", {})
        insts = snap.get("instances", [])
        accts = {int(a["id"]): a for a in snap.get("accounts", []) if a.get("id") is not None}
        now = time.monotonic()

        # 1. Clear stuck 'starting' / 'crashed' / 'error' / valid 'disconnected' instances
        closed_stuck = 0
        for inst in insts:
            st = inst.get("state")
            if isinstance(st, dict):
                st = st.get("kind")
            st_l = str(st or "").lower()
            iid = inst.get("id") or inst.get("instanceId")
            aid = inst.get("accountId")
            note_l = str(inst.get("note") or "").lower()
            acc_ok = accts.get(int(aid), {}).get("status") == "valid" if aid is not None else True
            has_human_gate = any(k in note_l for k in ("human check", "lock", "challenge", "captcha"))
            uname = str(accts.get(int(aid), {}).get("username", f"#{aid}")) if aid is not None else str(iid)[:8]
            if not iid:
                continue
            is_stuck_start = st_l == "starting" and (not auto_mode or (now - self._starting_since.get(str(iid), now) >= 40.0))
            is_recoverable_dc = (st_l == "disconnected") and acc_ok and (not has_human_gate)
            is_bad = st_l in ("crashed", "error", "failed")
            if is_stuck_start or is_bad or is_recoverable_dc:
                try:
                    self.mcp.call_tool("close", {"id": iid, "force": True})
                    closed_stuck += 1
                    self._log(f"{prefix} Closed {st_l} instance: {uname}", "warn")
                except Exception as exc:
                    self._log(f"{prefix} Skipped {uname}: {str(exc)[:35]}", "dim")

        # 2. Check locked/challenged accounts so user sees them clearly (never bypasses human checks)
        locked_names = [
            str(a.get("username", f"#{a.get('id')}"))
            for a in accts.values()
            if a.get("status") not in (None, "valid")
        ]
        if locked_names:
            preview = ", ".join(locked_names[:3]) + (f" +{len(locked_names)-3}" if len(locked_names) > 3 else "")
            self._log(f"🔒 Needs manual unlock in RoALT: {preview}", "err")

        # 3. Repair 4-second / SingleInstanceGuard Roblox crash bug
        did_launch_fix = False
        if (not auto_mode) or closed_stuck > 0 or self._recent_single_instance_crash(time.time() - 15.0):
            self._log(f"{prefix} Running 4s Roblox launch repair (8s)…", "info")
            try:
                res_fix = self._act_fix_launch()
                did_launch_fix = True
                self._log(f"{prefix} {res_fix}", "ok")
            except Exception as exc:
                self._log(f"{prefix} 4s repair skipped: {str(exc)[:40]}", "warn")

        # 4. Retry any failed relaunches in RoALT
        retried = 0
        try:
            r_res = self.mcp.call_tool("retry_relaunch", {})
            if isinstance(r_res, dict) and r_res.get("retried"):
                retried = int(r_res["retried"])
                self._log(f"{prefix} Retried {retried} dropped relaunch(es)", "ok")
        except Exception:
            pass

        # 5. Re-apply Anti-AFK, CPU cap & Trim RAM to all inGame clients
        # (Never auto-reopen manually closed team accounts — use each team's manual ↻ button for that!)
        ing = self._get_ingame_instances()
        tuned = 0
        for inst in ing:
            iid = inst.get("id") or inst.get("instanceId")
            if not iid:
                continue
            try:
                if self.anti_afk_enabled and inst.get("antiAfk"):
                    self.mcp.call_tool("set_anti_afk", {"id": iid, "enabled": False})
                if self.custom_cpu_cap is not None and not (self.headless_enabled or self._headless_hwnds):
                    self.mcp.call_tool("set_limits", {"id": iid, "limits": {"cpuCap": self.custom_cpu_cap, "eco": True, "trimEveryMin": 10}})
                self.mcp.call_tool("trim_memory", {"id": iid})
                tuned += 1
            except Exception:
                pass

        # 6. Check if any non-headless Roblox windows are minimized so user knows why they aren't visible
        try:
            u32 = ctypes.windll.user32
            min_names = [
                re.split(r"[\s·\-–—]+", t.strip())[0]
                for h, t in self._collect_roblox_windows()
                if u32.IsIconic(h) and (h not in self._headless_hwnds) and t.strip()
            ]
            if min_names:
                preview = ", ".join(min_names[:3]) + (f" +{len(min_names)-3}" if len(min_names) > 3 else "")
                self._log(f"ℹ Minimized inGame ({len(min_names)}): {preview} → click Show All", "info")
        except Exception:
            pass

        parts = []
        if closed_stuck:
            parts.append(f"{closed_stuck} cleared")
        if did_launch_fix:
            parts.append("4s fixed")
        if retried:
            parts.append(f"{retried} retried")
        if tuned:
            parts.append(f"{tuned} tuned")
        summary = " • ".join(parts) if parts else "All healthy!"
        return f"Fix All: {summary}"

    def _get_ingame_instances(self) -> list[dict]:
        data = None
        try:
            data = self.mcp.call_tool("status", {})
        except Exception:
            pass
        insts = self.instances
        if isinstance(data, list) and data:
            insts = data[0].get("data", {}).get("instances", [])
        return [
            i for i in insts
            if (i.get("state") == "inGame")
            or (isinstance(i.get("state"), dict) and i["state"].get("kind") == "inGame")
        ]

    # ==================== STATUS POLL & CLEAN SHUTDOWN ====================

    def _poll_status(self) -> None:
        def worker():
            try:
                data = self.mcp.call_tool("status", {})
                if isinstance(data, list) and data:
                    snap = data[0].get("data", {})
                    insts = snap.get("instances", [])
                    favs = self._sorted_favourites(snap.get("favourites", []))
                    accts = snap.get("accounts", [])
                    self.instances = insts
                    self.accounts = accts
                    self.favourites = favs

                    team_changed = self._reconcile_teams_from_snapshot(snap)

                    fav_sig = tuple((f.get("id"), f.get("name")) for f in favs)
                    accts_sig = tuple((a.get("id"), a.get("username"), a.get("status")) for a in accts)
                    active_ids = self._active_account_ids()
                    counts_sig = tuple(
                        (
                            f.get("id"),
                            tuple(self.team_accounts.get(str(f.get("id")), [])),
                            sum(1 for a in self.team_accounts.get(str(f.get("id")), []) if a in active_ids),
                        )
                        for f in favs
                    )
                    need_team_redraw = (
                        team_changed
                        or (fav_sig != self._last_fav_sig)
                        or (counts_sig != self._last_team_counts_sig)
                        or (accts_sig != self._last_accts_sig)
                    )
                    need_badge_sync = team_changed or (fav_sig != self._last_fav_sig) or (accts_sig != self._last_accts_sig) or (counts_sig != self._last_team_counts_sig)
                    self._last_fav_sig = fav_sig
                    self._last_team_counts_sig = counts_sig
                    self._last_accts_sig = accts_sig

                    in_game = 0
                    active_total = 0
                    stuck_count = 0
                    dc_recoverable = 0
                    now_m = time.monotonic()
                    id_to_uname = {int(a["id"]): str(a.get("username", f"#{a['id']}")) for a in accts if a.get("id") is not None}
                    id_to_status = {int(a["id"]): str(a.get("status", "")) for a in accts if a.get("id") is not None}
                    curr_states: dict[str, tuple[str, str]] = {}

                    auto_capped_this_tick = 0
                    for inst in insts:
                        iid = str(inst.get("id") or inst.get("instanceId") or "")
                        st = inst.get("state")
                        if isinstance(st, dict):
                            st = st.get("kind")
                        st_l = str(st or "").lower()
                        aid = inst.get("accountId")
                        uname = id_to_uname.get(int(aid), f"#{aid}") if aid is not None else iid[:8]
                        if iid:
                            curr_states[iid] = (uname, st_l)
                        if st_l == "ingame":
                            in_game += 1
                            active_total += 1
                            self._starting_since.pop(iid, None)
                            t_in = self._ingame_since.setdefault(iid, now_m) if iid else now_m
                            # Keep RoALT native antiAfk OFF while SongzaALTS Anti-AFK Guard is ON so RoALT never resizes/pops windows
                            if self.anti_afk_enabled and inst.get("antiAfk") is True and iid:
                                try:
                                    self.mcp.call_tool("set_anti_afk", {"id": iid, "enabled": False})
                                except Exception:
                                    pass
                            # Auto-Sync Tuning CPU Cap % on newly joined / relaunched clients after 20s load grace
                            # (Skipped whenever Headless is active so RoALT never double-caps or freezes hidden scripts!)
                            if (
                                self.custom_cpu_cap is not None
                                and not (self.headless_enabled or self._headless_hwnds)
                                and iid
                                and (now_m - t_in) >= 20.0
                                and auto_capped_this_tick < 10
                            ):
                                cur_lim = inst.get("limits") or {}
                                if cur_lim.get("cpuCap") != self.custom_cpu_cap or not cur_lim.get("eco"):
                                    try:
                                        self.mcp.call_tool(
                                            "set_limits",
                                            {"id": iid, "limits": {"cpuCap": self.custom_cpu_cap, "eco": True, "trimEveryMin": 10}},
                                        )
                                        auto_capped_this_tick += 1
                                        self._log(f"❄ Auto-capped {uname} → {self.custom_cpu_cap}% CPU + Eco", "ok")
                                    except Exception:
                                        pass
                        elif st_l in ("starting", "joining", "relaunching"):
                            active_total += 1
                            self._ingame_since.pop(iid, None)
                            if st_l == "starting" and iid:
                                t0 = self._starting_since.setdefault(iid, now_m)
                                if now_m - t0 >= 45.0:
                                    stuck_count += 1
                        elif st_l == "disconnected":
                            self._starting_since.pop(iid, None)
                            self._ingame_since.pop(iid, None)
                            note_l = str(inst.get("note") or "").lower()
                            has_gate = any(k in note_l for k in ("human check", "lock", "challenge", "captcha"))
                            if (not has_gate) and (aid is None or id_to_status.get(int(aid)) == "valid"):
                                dc_recoverable += 1
                        else:
                            self._starting_since.pop(iid, None)
                            self._ingame_since.pop(iid, None)

                    # Live Console: Detect instance state transitions
                    if self._prev_inst_states:
                        for iid, (uname, st_l) in curr_states.items():
                            prev = self._prev_inst_states.get(iid)
                            if prev is None and st_l in ("starting", "joining", "ingame"):
                                self._log(f"▶ {uname}: {st_l}", "ok" if st_l == "ingame" else "info")
                            elif prev is not None and prev[1] != st_l:
                                lvl = "ok" if st_l == "ingame" else ("err" if st_l in ("exited", "crashed", "error", "failed") else "warn")
                                sym = "✓" if st_l == "ingame" else ("⚠" if lvl == "err" else "•")
                                self._log(f"{sym} {uname}: {prev[1]} → {st_l}", lvl)
                    self._prev_inst_states = curr_states

                    # Live Console: Stream new RoALT recent_activity events
                    try:
                        acts = self.mcp.call_tool("recent_activity", {"limit": 12})
                        if isinstance(acts, list) and acts:
                            acts_sorted = sorted(acts, key=lambda x: int(x.get("id", 0)))
                            if not self._activity_seeded:
                                self._last_activity_id = int(acts_sorted[-1].get("id", 0))
                                self._activity_seeded = True
                            else:
                                for ev in acts_sorted:
                                    eid = int(ev.get("id", 0))
                                    if eid <= self._last_activity_id:
                                        continue
                                    self._last_activity_id = eid
                                    kind = str(ev.get("kind", ""))
                                    detail = str(ev.get("detail", ""))
                                    if kind == "agent" and detail.startswith("SongzaALTS:"):
                                        continue
                                    aid = ev.get("accountId")
                                    who = f"{id_to_uname.get(int(aid), f'#{aid}')} " if aid is not None else ""
                                    low_d = detail.lower()
                                    if "human check" in low_d or "lock" in low_d or "challenge" in low_d:
                                        self._log(f"🔒 {who}{detail}", "err")
                                    elif "fail" in low_d or "crash" in low_d or "err" in low_d:
                                        self._log(f"⚠ {who}{kind}: {detail}", "warn")
                                    else:
                                        self._log(f"• {who}{kind}: {detail}", "dim")
                    except Exception:
                        pass

                    # Optional background Auto-Heal (45s cooldown) — ONLY triggers on real stuck/disconnected/SingleInstanceGuard crashes,
                    # NEVER re-launches accounts the user intentionally closed!
                    si_crash = self._recent_single_instance_crash(time.time() - 8.0)
                    if si_crash:
                        self._log("⚠ SingleInstanceGuard crash detected (even from RoALT)!", "err")
                    if (
                        self.auto_heal_enabled
                        and not self._busy
                        and not self._queue_running
                        and (stuck_count > 0 or dc_recoverable > 0 or si_crash)
                        and (now_m - self._last_auto_heal_ts >= 45.0)
                    ):
                        self._last_auto_heal_ts = now_m
                        self.root.after(0, lambda: self._run_action("Auto-Heal fixing…", self._act_autofix_all, True))

                    su = snap.get("systemUsage") or {}
                    cpu = int(round(su.get("cpuPct", 0)))
                    ram_gb = su.get("memUsedMb", 0) / 1024.0
                    cpu_col = self.TEXT if cpu < 70 else (self.IOS_AMBER if cpu < 88 else self.IOS_ROSE)
                    self._connected = True

                    issues = stuck_count + dc_recoverable
                    health_txt = (
                        f"⚠ {stuck_count} stuck • {dc_recoverable} disconnected"
                        if issues
                        else f"✓ All {in_game} active clients healthy"
                    )
                    health_col = self.IOS_AMBER if issues else self.IOS_GREEN

                    def update_ui():
                        self.mini_pill.configure(text=f" {in_game} • {cpu}% ", fg=self.TEXT)
                        self.stat_clients.set_value(f"{in_game}/{active_total}", self.IOS_GREEN if in_game else self.MUTED)
                        self.stat_cpu.set_value(f"{cpu}%", cpu_col)
                        self.stat_ram.set_value(f"{ram_gb:.1f}G", self.IOS_SKY)
                        if self._console_health_lbl:
                            self._console_health_lbl.configure(text=health_txt, fg=health_col)
                        self._refresh_drop_banner()
                        if self.active_tab == 1 and need_team_redraw and not self._is_holding_btn:
                            self._rebuild_teams_grid()
                            self._fit_height()
                        if need_badge_sync and self.badges_enabled:
                            self._refresh_badges_now()

                    self.root.after(0, update_ui)
            except Exception:
                self._connected = False
                self.root.after(0, lambda: self.mini_pill.configure(text=" offline ", fg=self.IOS_ROSE))
            finally:
                self.root.after(3000, self._poll_status)

        threading.Thread(target=worker, daemon=True).start()

    def _on_close(self) -> None:
        self._keepalive_stop_evt.set()
        self._headless_scan_stop_evt.set()
        self._headless_wake_evt.set()
        self._queue_cancel_evt.set()
        if not self._restarting_for_update:
            self._restore_all_headless_on_exit()
        self._headless_limiter.clear_all()
        self._save_settings()
        self.hotkey_mgr.stop()
        self.tip.hide()
        self._clear_all_badges()
        self.mcp.close()
        try:
            if os.path.exists(PID_FILE):
                with open(PID_FILE, "r", encoding="utf-8") as f:
                    if f.read().strip() == str(os.getpid()):
                        os.remove(PID_FILE)
        except Exception:
            pass
        self.root.destroy()

    def run(self) -> None:
        self.root.mainloop()


def _replace_existing_instance() -> None:
    """Single-instance handoff: gracefully close any existing SongzaALTS so it saves its latest
    config to songza_settings.json before this new instance loads the exact same config."""
    my_pid = os.getpid()
    u32 = ctypes.windll.user32
    k32 = ctypes.windll.kernel32
    old_pids: set[int] = set()
    old_hwnds: list[int] = []

    # 1. Find any existing SongzaALTS window(s)
    WNDENUMPROC = ctypes.WINFUNCTYPE(ctypes.c_bool, wt.HWND, wt.LPARAM)

    def _cb(hwnd, _lp):
        tlen = u32.GetWindowTextLengthW(hwnd)
        if tlen == 10:  # len("SongzaALTS")
            buf = ctypes.create_unicode_buffer(12)
            u32.GetWindowTextW(hwnd, buf, 12)
            if buf.value == "SongzaALTS":
                pid = wt.DWORD(0)
                u32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
                if pid.value and pid.value != my_pid:
                    old_pids.add(int(pid.value))
                    old_hwnds.append(int(hwnd))
        return True

    try:
        u32.EnumWindows(WNDENUMPROC(_cb), 0)
    except Exception:
        pass

    # 2. Also check songza.pid in case an older instance was still starting up
    try:
        if os.path.exists(PID_FILE):
            with open(PID_FILE, "r", encoding="utf-8") as f:
                raw = f.read().strip()
            if raw.isdigit():
                p = int(raw)
                if p != my_pid and p > 0:
                    # Verify process is actually python/pythonw before touching it
                    h = k32.OpenProcess(0x1000, False, p)  # PROCESS_QUERY_LIMITED_INFORMATION
                    if h:
                        try:
                            name_buf = ctypes.create_unicode_buffer(260)
                            sz = wt.DWORD(260)
                            if k32.QueryFullProcessImageNameW(h, 0, name_buf, ctypes.byref(sz)):
                                exe_low = os.path.basename(name_buf.value).lower()
                                if exe_low in ("python.exe", "pythonw.exe"):
                                    old_pids.add(p)
                        finally:
                            k32.CloseHandle(h)
    except Exception:
        pass

    # 3. Ask old instance(s) to close gracefully via WM_CLOSE (flushes songza_settings.json & cleans badges/hotkeys)
    for hwnd in old_hwnds:
        try:
            u32.PostMessageW(hwnd, 0x0010, 0, 0)  # WM_CLOSE
        except Exception:
            pass

    # 4. Wait up to 1.8s for clean exit; force-terminate only if hung
    for pid in old_pids:
        h = k32.OpenProcess(0x00100000 | 0x0001, False, pid)  # SYNCHRONIZE | TERMINATE
        if not h:
            continue
        try:
            if k32.WaitForSingleObject(h, 1800) == 258:  # WAIT_TIMEOUT
                k32.TerminateProcess(h, 0)
                k32.WaitForSingleObject(h, 500)
        finally:
            k32.CloseHandle(h)

    if old_pids:
        time.sleep(0.15)

    # 5. Record our own PID
    try:
        with open(PID_FILE, "w", encoding="utf-8") as f:
            f.write(str(my_pid))
    except Exception:
        pass


if __name__ == "__main__":
    if "--update" in sys.argv:
        updated, msg = check_and_apply_update(timeout=5.0)
        print(msg)
        sys.exit(0)
    _replace_existing_instance()
    SongzaAltsApp().run()

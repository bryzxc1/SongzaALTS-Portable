# SongzaALTS Portable

A lightweight, zero-dependency Windows 10/11 glass overlay for managing **30–70+ Roblox clients** with **Headless Mode**, **Triple-Guard Anti-AFK**, **RoALT Team Sync**, and **Live CPU/FPS/RAM Tuning**.

## Features

- **Headless Manager (OS-Level, Anti-Tamper Safe)**
  - Auto-hides Roblox windows using a zero-spike sequence (**nested Win32 Job Object 2% Hard CPU Cap** + **Win11 Efficiency Mode** → `SW_MINIMIZE` native render throttle → `SW_HIDE` → staggered RAM trim) with an **8s launch grace** so new clients load cleanly.
  - Applies Windows **BelowNormal priority**, **Win10/11 Efficiency Mode (EcoQoS)**, and periodic **RAM Working Set trim** per hidden client — zero binary patching or memory injection.
  - Click any client row in **Tuning → Headless Manager** to toggle individual accounts between `hidden` and `shown`, or use **Hide / Show All**.
  - Automatically restores all hidden windows back to visible on exit so no client is ever left orphaned.
- **Headless-Safe Triple-Guard Anti-AFK (30–70+ Accounts)**
  - **Active PC Mode:** Batched off-screen `SW_SHOWNOACTIVATE` pump-wake (10 clients per batch, zero focus steal, zero screen flash) + 2x FPS-adaptive `PostMessageW` (~9s for 70 headless accounts).
  - **AFK / Overnight Mode (≥25s idle):** Micro-peek wake + temporary priority lift + real OS 2x `SendInput(VK_F13)` + immediate re-hide & RAM trim.
  - **Mid-Sweep & Lock-Screen Fallback:** Immediately yields focus if you move the mouse and finishes remaining headless windows via batched off-screen wake.
- **RoALT Teams & Auto-Sync (Optional Companion)**
  - Auto-syncs teams, renames, account lists, and window team badges with RoALT (plus a manual `↻ Sync` button).
  - Sequential **Multi-Team Queue** with custom delay (`sec` / `min`), **Drop Banner & Reconnect**, and **Auto-Heal** for stuck/4s-crash launches.
- **Live Tuning & Window Controls**
  - **Tile Grid** & **Micro Grid** (responsive **8/row**, grouped by team, auto-reflows when clients join/leave), **FPS Limit**, **Live CPU Cap %**, **Free RAM** (works even without RoALT), **Quick Profiles**, **Global Hotkeys**, and **Start with Windows**.

## Requirements

- **Windows 10 / 11**
- **Python 3.9+** (standard installer with Tkinter — no `pip install` required)
- *(Optional)* **RoALT** installed in its default `%LOCALAPPDATA%\Programs\RoALT\RoALT.exe` path for Teams, CPU Cap, and Auto-Heal features. Headless Manager, Win32 Anti-AFK, and Free RAM work standalone even without RoALT.

## Quick Start

1. Download this repository (Code → **Download ZIP**) and extract it anywhere, or clone it:
   ```powershell
   git clone https://github.com/bryzxc1/SongzaALTS-Portable.git
   cd SongzaALTS-Portable
   ```
2. Double-click **`Launch_SongzaALTS.bat`** (auto-checks GitHub for updates on launch, skips cleanly if offline).
3. Open **Tuning → Headless Manager** (or click **Headless Manager** on the **Controls** tab) to enable headless mode and adjust your scan interval.

## Auto-Update

- **Automatic on Relaunch:** Double-clicking `Launch_SongzaALTS.bat` automatically pulls the latest `roalt_overlay.py` from GitHub before starting.
- **In-App Button:** Open **Tuning → Auto-Update → `↻ Update`** to pull the latest release and relaunch without losing settings or showing hidden headless windows.
- **PowerShell One-Liner** (run inside your `SongzaALTS_Portable` folder to update & relaunch anytime):
  ```powershell
  iwr "https://raw.githubusercontent.com/bryzxc1/SongzaALTS-Portable/main/roalt_overlay.py" -OutFile roalt_overlay.py; iwr "https://raw.githubusercontent.com/bryzxc1/SongzaALTS-Portable/main/Launch_SongzaALTS.bat" -OutFile Launch_SongzaALTS.bat; .\Launch_SongzaALTS.bat
  ```

## Files

| File | Description |
| --- | --- |
| `roalt_overlay.py` | Main portable Python application (Win32 + Tkinter, zero third-party deps) |
| `Launch_SongzaALTS.bat` | One-click silent launcher (`pythonw` / `pyw`) |

*Local configuration files (`songza_settings.json`, `songza_teams.json`, `songza.pid`) are created automatically on first launch and excluded from Git.*

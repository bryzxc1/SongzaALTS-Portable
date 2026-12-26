# SongzaALTS

Lightweight Windows manager for running and organizing multiple Roblox accounts alongside RoALT — pure OS-level window and process controls with zero scripts, zero injection, and zero external Python packages.

## Features

- **Headless Mode (`Ultra` / `Fast` / `Turbo`)** — Hides Roblox windows off-screen while keeping them alive with lower CPU & RAM usage; click any account to peek and hide again.
- **Headless-Safe Anti-AFK** — Keeps accounts active every 8 minutes without resizing windows or stealing focus.
- **Window Alignment** — Auto-arranges visible windows into a responsive grid (`Tile Grid` / `Micro Grid` 8 per row) while protecting fullscreen windows.
- **Teams & Queue** — Syncs teams with RoALT, supports multi-team launch queues with custom delays, reconnect-dropped-only, and safe hold-to-stop controls.
- **Performance & Auto-Update** — Quick FPS/CPU/RAM controls, customizable hotkeys, window team tags, desktop shortcut icon, and 1-click GitHub updates (`↻ Update`) that keep your saved settings and teams intact.

## Requirements

- Windows 10 or 11
- Python 3.9+ (built-in standard library only — no `pip install` needed)
- RoALT (optional, for team launching & syncing)

## Usage

1. Download or clone this repository anywhere on your PC.
2. Double-click **`Launch_SongzaALTS.bat`** (automatically checks for updates on launch).
3. Go to **Tuning → `★ Icon`** to create a Desktop shortcut with the SongzaALTS icon.

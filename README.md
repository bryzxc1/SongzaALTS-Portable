# SongzaALTS Portable

Clean, lightweight Windows overlay & **OS-level Headless Manager** for running **30–70+ Roblox accounts** with [RoALT](https://github.com/) — works in **any Roblox game** with zero scripts, zero injection, and zero external Python packages.

---

## Features

### Headless Mode (3 Speed Modes)
- **Ultra** — Minimizes + hides windows with Win11 Efficiency Mode & **1–2% hard OS CPU cap** (~10% total CPU on 26+ accounts; ideal for pure AFK).
- **Fast** — Off-screen awake cloak (invisible on screen & taskbar) + Efficiency Mode so game UI & animations keep running smoothly with lower CPU.
- **Turbo** — Off-screen awake cloak with **no CPU limit** (lifts RoALT CPU cap automatically while active) for full speed in any game.
- **Per-account toggle** — Click any account in the list to peek at its window (opens large in center) and click again to hide.

### Triple-Guard Anti-AFK (Headless-Safe)
- Works for **30–70+ accounts** whether windows are visible or hidden in Headless Mode.
- **Layer 1:** Syncs RoALT's native Anti-AFK on in-game clients.
- **Layer 2:** Batched off-screen `PostMessageW` keep-alive waves (zero focus steal while you use your PC).
- **Layer 3:** Automatic real OS `SendInput` (`VK_F13`) sweep when the PC is idle ≥25s.

### Window Alignment & Controls
- **Tile Grid (`F7`)** & **Micro Grid (`F8`)** — Groups windows by Team in a responsive **8-per-row** layout (auto-protects fullscreen/maximized windows).
- **Hide All (`F6`)** & **Show All (`F5`)** — Unified with Headless Mode for instant hide/show & align.
- **AFK Farm Mode** — One-click CPU Cap + Free RAM + Anti-AFK + layout setup.
- **Limit CPU / Free RAM / Full CPU / Retry / Fix All** — Live tuning and crash/stuck-launch recovery.

### Teams & Queue Manager
- Auto-syncs teams & accounts from RoALT (`↻ Sync`).
- **Edit Accounts (`✎`)** — Searchable, naturally sorted, scrollable account picker with `All` / `Clear`, `LOCKED` indicator, and pinned `Save Team` button.
- **Reconnect Dropped Only (`↻`)** — Relaunches only missing accounts in a team.
- **Multi-Team Queue** — Launch checked teams sequentially with custom `sec`/`min` delay.
- **Hold-to-Stop** — Safe hold-to-confirm buttons for closing one team or all clients.

### Tuning, Auto-Heal & Auto-Update
- **FPS Limit** & **Live CPU Cap %** + quick presets (`Max Alts`, `Balanced`, `Full Speed`).
- **Global Hotkeys** (`F5`–`F8` customizable), **Window Team Tags**, **Start with Windows**, and **Desktop Shortcut (`★ Icon`)** with custom SongzaALTS icon.
- **Auto-Heal Monitor** & structured **Logs** (`OK`, `INFO`, `WARN`, `ALRT`).
- **1-Click GitHub Self-Update (`↻ Update`)** — Keeps `roalt_overlay.py`, `Launch_SongzaALTS.bat`, and `songza_icon.ico` up to date without losing your saved settings or teams.

---

## Requirements
- Windows 10 or 11
- Python 3.9+ (stdlib only — no `pip install` needed)
- RoALT (optional, for team launching & account syncing)

## Usage
1. Clone or download this folder anywhere on your PC.
2. Double-click **`Launch_SongzaALTS.bat`** (auto-updates from GitHub on launch).
3. Click **Tuning → `★ Icon`** to add the SongzaALTS icon shortcut to your Desktop.

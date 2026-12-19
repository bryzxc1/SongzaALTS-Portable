@echo off
cd /d "%~dp0"
where pythonw >nul 2>&1
if %errorlevel%==0 (
    pythonw "%~dp0roalt_overlay.py" --update
    start "" pythonw "%~dp0roalt_overlay.py"
) else (
    pyw "%~dp0roalt_overlay.py" --update
    start "" pyw "%~dp0roalt_overlay.py"
)

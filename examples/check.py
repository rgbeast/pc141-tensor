#!/usr/bin/env python3
"""Compatibility entry point for the integrated Lean 4.35.0 verifier."""

from pathlib import Path
import runpy
import sys


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    sys.dont_write_bytecode = True
    if "--probe" in sys.argv:
        sys.argv.remove("--probe")
    runpy.run_path(str(root / "verification/combined.py"), run_name="__main__")

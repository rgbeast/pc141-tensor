#!/usr/bin/env python3
"""Offline positive and negative controls for the public TensorWightman pin."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = Path(".lake/packages/tensorWightman")
DRIVER = Path("verification/dependency.py")
PIN = Path("verification/tensor-pin.json")


def check(root, error=None, *args):
    result = subprocess.run([sys.executable, "-B", DRIVER, *args], cwd=root, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if error is None:
        if result.returncode or "Proof inputs SHA-256 " not in result.stdout:
            raise SystemExit(result.stdout or "Missing positive pin check")
    elif not result.returncode or error not in result.stdout:
        raise SystemExit(f"Expected refusal containing {error!r}, got {result.stdout!r}")


def exercise(base):
    for name in [PIN, DRIVER, Path("lakefile.toml"), Path("lake-manifest.json"),
                 Path("lean-toolchain")]:
        (base / name.parent).mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, base / name)
    repo = base / PACKAGE
    check(base, "Missing TensorWightman")
    repo.parent.mkdir(parents=True)
    # No fetch or modification of the original checkout, even when HEAD is detached.
    subprocess.run(["git", "clone", "--quiet", "--no-hardlinks", "--no-checkout",
                    ROOT / PACKAGE, repo], check=True)
    pin = json.loads((base / PIN).read_text())
    rev = pin["commit"]
    subprocess.run(["git", "switch", "--quiet", "--detach", rev], cwd=repo, check=True)
    check(base)

    def reject(filename, old, new, message, *args):
        path = base / filename
        data = path.read_text()
        if old not in data:
            raise SystemExit(f"Inapplicable dependency control for {filename}")
        try:
            path.write_text(data.replace(old, new, 1))
            check(base, message, *args)
        finally:
            path.write_text(data)

    other = ("1" if rev[0] == "0" else "0") * 40
    reject("lakefile.toml", rev, other, "Lake configuration")
    reject("lakefile.toml", 'git = "' + pin["repository"] + '"',
           'path = "../local-library"', "Lake configuration")
    reject("lake-manifest.json", rev, other, "Lake manifest")
    manifest = json.loads((base / "lake-manifest.json").read_text())
    inherited = manifest["packages"][1]
    reject("lake-manifest.json", inherited["rev"], other, "Inherited Lake packages")
    reject("lean-toolchain", "leanprover", "unrelated", "Lean toolchains differ")
    reject(PIN, pin["proof_inputs_sha256"], other, "Wrong TensorWightman proof sources")
    reject(PIN, pin["driver_sha256"], other, "Wrong TensorWightman build driver")
    reject(PACKAGE / "lean-toolchain", "leanprover", "unrelated",
           "Changed tracked sources", "--fetch")
    for path in [PIN, Path("lakefile.toml"), Path("lake-manifest.json")]:
        file = base / path
        file.write_text(file.read_text().replace(rev, other))
    check(base, "Wrong revision")
    print("Dependency controls passed for the prepared package and ten invalid inputs")


def main():
    scratch = ROOT / ".build"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="pin-controls-") as folder:
        exercise(Path(folder))


if __name__ == "__main__":
    main()

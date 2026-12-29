#!/usr/bin/env python3
"""Locate and check the exact TensorWightman Git package selected by Lake."""

from __future__ import annotations

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

try:
    import tomllib
except ModuleNotFoundError:  # Python 3.10 with tomli
    import tomli as tomllib

sys.dont_write_bytecode = True
VER = Path(__file__).resolve().parent
CLIENT = VER.parent
PACKAGES = CLIENT / ".lake/packages"
NAME = "tensorWightman"
TENSOR = PACKAGES / NAME
PIN = VER / "tensor-pin.json"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def settings():
    """Compare the direct dependency in the two Lake files with the proof pin."""
    pin = json.loads(PIN.read_text())
    url, rev = pin["repository"], pin["commit"]
    require(url == "https://github.com/rgbeast/TensorWightman.git"
            and re.fullmatch(r"[a-f0-9]{40}", rev), "Invalid TensorWightman Git pin")
    config = tomllib.loads((CLIENT / "lakefile.toml").read_text())
    expected = {"name": NAME, "git": url, "rev": rev}
    require(config["name"] == "pc141Tensor" and config.get("require") == [expected]
            and config.get("packagesDir", ".lake/packages") == ".lake/packages",
            "Lake configuration does not match the reviewed TensorWightman revision")
    manifest = json.loads((CLIENT / "lake-manifest.json").read_text())
    first = {"type": "git", "name": NAME, "url": url, "subDir": None,
             "rev": rev, "inputRev": rev, "scope": "", "configFile": "lakefile.toml",
             "manifestFile": "lake-manifest.json", "inherited": False}
    require(manifest["packagesDir"] == ".lake/packages" and manifest["packages"][0] == first,
            "Lake manifest does not select the pinned Git dependency")
    return pin, manifest


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True,
                                   env=dict(os.environ, GIT_OPTIONAL_LOCKS="0")).strip()


def check_checkout(repo, rev):
    require((repo / ".git").exists(), f"Missing Git package at {repo}")
    require(git(repo, "rev-parse", "HEAD") == rev, f"Wrong revision at {repo}, expected {rev}")
    require(not git(repo, "status", "--porcelain", "--untracked-files=no"),
            f"Changed tracked sources at {repo}")


def fetch():
    """Install just the small library for users with an existing Mathlib installation."""
    pin, _ = settings()
    if TENSOR.exists():
        return
    PACKAGES.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=PACKAGES, prefix="fetch-tensor-") as folder:
        repo = Path(folder) / NAME
        subprocess.run(["git", "clone", "--no-checkout", pin["repository"], str(repo)], check=True)
        subprocess.run(["git", "switch", "--detach", pin["commit"]], cwd=repo, check=True)
        check_checkout(repo, pin["commit"])
        repo.rename(TENSOR)


def check_files():
    pin, manifest = settings()
    require(TENSOR.is_dir(),
            "Missing TensorWightman. Run lake exe cache get, or with prepared dependencies "
            "run python3 -B verification/dependency.py --fetch")
    check_checkout(TENSOR, pin["commit"])
    shared = json.loads((TENSOR / "lake-manifest.json").read_text())
    inherited = [dict(p, inherited=True) for p in shared["packages"]]
    require(manifest == dict(shared, name="pc141Tensor",
                             packages=[manifest["packages"][0], *inherited]),
            "Inherited Lake packages differ from the pinned library")
    require((CLIENT / "lean-toolchain").read_bytes() == (TENSOR / "lean-toolchain").read_bytes(),
            "Lean toolchains differ")
    source = TENSOR / "verification/build.py"
    require(sha256(source.read_bytes()).hexdigest() == pin["driver_sha256"],
            "Wrong TensorWightman build driver")
    return pin


def load_driver():
    """Use the verified library driver, regardless of the caller's Python search path."""
    check_files()
    source = TENSOR / "verification/build.py"
    spec = importlib.util.spec_from_file_location("tensorwightman_build", source)
    core = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(core)
    require(core.ROOT == TENSOR.resolve(), "Unexpected build driver root")
    return core


def validate(core, tensor, digest):
    pin = check_files()
    require(tensor.resolve() == core.ROOT == TENSOR.resolve(),
            "The verifier and Lake must use the same TensorWightman package")
    require(pin["proof_inputs_sha256"] == digest, "Wrong TensorWightman proof sources")
    return pin["commit"]


def installation(core, args):
    """The application's Lake packages sit one level above the library's own packages."""
    if args.lean_env is not None and not args.lake_deps:
        return core.Installation(args)

    class LakeInstallation(core.Installation):
        def __init__(self):
            self.env = core.scratch_env(CLIENT / ".build/verify/tmp")
            self.lean = "lean"
            self.packages = PACKAGES
            self.mathlib = PACKAGES / "mathlib"
            self.version = core.run([self.lean, "--version"], CLIENT, self.env, True)
            commit = core.run([self.lean, "--githash"], CLIENT, self.env, True)
            pin = (CLIENT / "lean-toolchain").read_text().strip().split(":v")[-1]
            require(commit == core.COMMIT and f"version {pin}," in self.version, self.version)
            self.toolchain = f"Lean {pin} commit {commit}"
            self.paths, self.pins = [], {}
            # Only external dependencies may enter the initial kernel environment.
            # Both project trees are compiled and replayed separately.
            for package in json.loads((TENSOR / "lake-manifest.json").read_text())["packages"]:
                name, rev = package["name"], package["rev"]
                require(package["type"] == "git" and re.fullmatch("[a-f0-9]{40}", rev),
                        f"Unpinned package {name}")
                repo = PACKAGES / name
                check_checkout(repo, rev)
                self.pins[name] = rev
                lib = repo / ".lake/build/lib/lean"
                if lib.is_dir():
                    self.paths.append(lib)
            require((self.mathlib / ".lake/build/lib/lean/Mathlib").is_dir(),
                    "Missing compiled Mathlib. Run lake exe cache get")
            self.id = core.key([self.version, self.pins])

    return LakeInstallation()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true",
                        help="clone only the pinned TensorWightman package if absent")
    args = parser.parse_args()
    if args.fetch:
        fetch()
    core = load_driver()
    tw, _ = core.tensor_sources()
    digest = core.fingerprint(core.ROOT, core.tensor_inputs(tw))
    revision = validate(core, TENSOR, digest)
    print(f"TensorWightman {revision}\nProof inputs SHA-256 {digest}")


if __name__ == "__main__":
    main()

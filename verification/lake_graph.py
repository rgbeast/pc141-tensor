#!/usr/bin/env python3
"""Check all Lake imports without building packages or performing network fetches."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
import combined
from combined import CLIENT, sources

from dependency import TENSOR, installation as make_installation, load_driver, validate


def path_override(package, installation):
    name = package["name"]
    path = installation.mathlib if name == "mathlib" else installation.packages / name
    return {"type": "path", "dir": str(path), "copy": False,
            **{k: package[k] for k in
               ("name", "scope", "configFile", "manifestFile", "inherited")}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    layout = parser.add_mutually_exclusive_group()
    layout.add_argument("--lean-env", type=Path, default=os.environ.get("LEAN_ENV"),
                        help="prepared Lean toolchain and read-only dependency objects")
    layout.add_argument("--lake-deps", action="store_true",
                        help="use the packages in this application checkout")
    parser.add_argument("--contract", action="store_true",
                        help="also run the main consumer via Lake using the verified project objects")
    args = parser.parse_args()
    build = load_driver()
    installation = make_installation(build, args)
    tw, _ = build.tensor_sources()
    digest = build.fingerprint(TENSOR, build.tensor_inputs(tw))
    revision = validate(build, TENSOR, digest)
    app, clients = sources()
    combined.check_earlier_graph(build, app, clients)
    print(f"Tensor Wightman revision {revision}")
    env = dict(installation.env, GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    command = ["lake", "--no-build"]
    config = None
    if args.lean_env is not None and not args.lake_deps:
        manifest = json.loads((TENSOR / "lake-manifest.json").read_text())
        local = {"version": manifest["version"], "packages": [
            path_override(p, installation) for p in manifest["packages"]]}
        config = CLIENT / ".lake/shared-packages.json"
        config.write_text(json.dumps(local, indent=2) + "\n")
        command = [str(Path(installation.lean).with_name("lake")),
                   "--packages=" + str(config), "--no-build"]
        env["PATH"] = str(Path(installation.lean).parent) + os.pathsep + env["PATH"]

    def lake(*args):
        return subprocess.check_output(command + list(args), cwd=CLIENT, env=env, text=True)
    paths = {Path(p).resolve() for p in lake("env", "printenv", "LEAN_PATH").strip().split(os.pathsep)}
    build.require(all(p.resolve() in paths for p in installation.paths), "Missing shared packages")
    build.require((TENSOR / ".lake/build/lib/lean").resolve() in paths, "Missing pinned TensorWightman dependency")
    observations = combined.observations()
    build.order(observations, allowed=tw.keys() | app.keys())
    modules = {**tw, **app, **observations}
    queries = ["+" + m + ":imports" for m in modules]
    report = lake("query", "--json", *queries).splitlines()
    build.require(len(report) == len(modules), "Incomplete Lake module graph")
    for (name, path), line in zip(modules.items(), report):
        expected = list(dict.fromkeys(build.IMPORT.findall(path.read_text())))
        build.require(json.loads(line) == expected, f"Lake imports differ for {name}: {line} vs {expected}")
    print(f"Lake resolved all {len(modules)} modules and {len(installation.paths)} shared packages")
    if config:
        print(f"Local package overrides written to {config}")
    if args.contract:
        client_out = CLIENT / ".build/verify/lib/lean"
        tensor_out = build.TENSOR_OUT / "lib/lean"
        extra_out = CLIENT / ".build/observations/lib/lean"
        env["LEAN_PATH"] = os.pathsep.join(map(str, [extra_out, client_out, tensor_out]))
        ordered = [Path(p) for p in lake("env", "printenv", "LEAN_PATH").strip().split(os.pathsep)]
        for name in modules:
            relative = Path(name.replace(".", "/") + ".olean")
            found = next((p / relative for p in ordered if (p / relative).is_file()), None)
            package_out = tensor_out if name in tw else client_out
            wanted = (extra_out if name in observations else package_out) / relative
            build.require(found and found.resolve() == wanted.resolve(),
                          f"Lake must resolve {name} to the verified build. Found {found}")
        path, count = combined.CONTRACTS[0]
        consumer = lake("env", "lean", "-j2", str(path.relative_to(CLIENT)))
        combined.check_contract(consumer, path, count)
        print(f"Lake consumer passed with {count} axiom reports")
        extra = combined.OBSERVATION_CONTRACT
        consumer = lake("env", "lean", "-j2", str(extra.relative_to(CLIENT)))
        combined.check_contract(consumer, extra, combined.OBSERVATION_COUNT)
        print(f"Lake consumer passed with {combined.OBSERVATION_COUNT} observation reports")


if __name__ == "__main__":
    main()

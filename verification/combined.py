#!/usr/bin/env python3
"""Check the PC-141 application, the earlier proof layers and Tensor Wightman together."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from zipfile import ZipFile
import re
import subprocess
import sys

sys.dont_write_bytecode = True
VER = Path(__file__).resolve().parent
CLIENT = VER.parent
sys.path.insert(0, str(VER))
import dependency as package
CONTRACTS = [
    (VER / "Contract.lean", 15),
    (VER / "FreeContract.lean", 5),
    (CLIENT / "limits/Contract.lean", 39),
    (CLIENT / "probe/Contract.lean", 7),
    (CLIENT / "examples/PC141Interior.lean", 6),
]
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


ORIGINAL = "1489780b94fee87f94759efe99b81fae3d6e7cddf5d29d2f942faceee32127bb"
FORBIDDEN = re.compile(
    r"\b(sorry(?:Ax)?|admit|native_decide|run_cmd|run_tac)\b|"
    r"^\s*(axiom|unsafe|partial|set_option\s+debug\.skipKernelTC)\b",
    re.MULTILINE,
)


def origin():
    data = (VER / "upstream.json").read_bytes()
    if sha256(data).hexdigest() != ORIGINAL:
        raise SystemExit("Changed provenance manifest")
    return json.loads(data)


# All library correspondences of the original 120 path checks, sorted by
# (root, role, earlier name, library name). Occurrences in different paths
# remain separate. The fifth column reports literal reachability after reuse.
LINKS = "1145854e1a173b36a7038a5c7827a012fc712e8470efa879ac115f75c612d085"
COLUMNS = "root\trole\tearlier\tlibrary\tearlier_reached"


def check_links(text):
    rows = text.splitlines()
    if not rows or rows[0] != COLUMNS or len(rows) != 777:
        raise SystemExit("Incomplete library path record")
    names = []
    for line in rows[1:]:
        root, role, earlier, library, seen = line.split("\t")
        if (seen not in {"0", "1"} or (role == "root" and seen != "1")
                or (role == "excluded" and seen != "0")):
            raise SystemExit(f"Inconsistent reachability at {root}: {earlier}")
        names.append("\t".join((root, role, earlier, library)) + "\n")
    if sha256("".join(names).encode()).hexdigest() != LINKS:
        raise SystemExit("The checked library paths differ from the reviewed correspondences")


def layer_contracts():
    lock = origin()
    reports = [(VER / "layers" / entry["file"], entry["reports"])
               for entry in lock["layer_contracts"].values()]
    if (list(lock["layer_contracts"]) != lock["layers"] or len(reports) != 18
            or sum(n for _, n in reports) != 944):
        raise SystemExit("Unexpected layer contract inventory")
    return reports


def provenance(archive=None):
    lock = origin()
    files = lock["original_sources_sha256"]
    if archive:
        if sha256(archive.read_bytes()).hexdigest() != lock["archive_sha256"]:
            raise SystemExit("Wrong PC-141 source archive")
        with ZipFile(archive) as z:
            prefix = "pc141-wightman/"
            for name, digest in files.items():
                if sha256(z.read(prefix + name)).hexdigest() != digest:
                    raise SystemExit(f"Original file mismatch at {name}")
            for layer, entry in lock["layer_contracts"].items():
                old = z.read(prefix + layer + "/verification/Contract.lean")
                if sha256(old).hexdigest() != entry["original_sha256"]:
                    raise SystemExit(f"Original contract mismatch at {layer}")
            last = z.read(prefix + "normalization/verification/sources.sha256")
            if sha256(last).hexdigest() != lock["normalization_lock"]:
                raise SystemExit("Wrong final upstream manifest")
        print(f"Checked {len(files)} original Lean modules and 18 contracts in {archive.name}", flush=True)
    return set(files)


def contract_report(installation, libs, path, expected):
    print(f"Checking {path.relative_to(CLIENT)}", flush=True)
    out = installation.command([str(path.relative_to(CLIENT))], libs, cwd=CLIENT, capture=True)
    return check_contract(out, path, expected)


def check_contract(out, path, expected):
    if "sorryAx" in out or "uses 'sorry'" in out:
        raise SystemExit(out)
    matches = REPORT.findall(out)
    names = re.findall(r"^#print axioms\s+(\S+)", path.read_text(), re.MULTILINE)
    if len(names) != expected or [name for name, _ in matches] != names:
        raise SystemExit(f"Unexpected axiom reports for {path}\n{out}")
    for name, text in matches:
        if not {a.strip() for a in text.split(",")} <= ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {text}")
    return "\n".join(f"'{name}' depends on axioms: [{axs}]" for name, axs in matches)


OBSERVATION_CONTRACT = VER / "Observations.lean"
OBSERVATION_COUNT = 119


def observations():
    """Additional consumers downstream of all 610 modules in the historical comparison."""
    modules = {p.stem: p for p in sorted((CLIENT / "observations").glob("PC141*.lean"))}
    if len(modules) != 11:
        raise SystemExit("Changed observation module inventory")
    return modules


def sources(archive=None):
    base = CLIENT / "upstream"
    upstream = sorted(base.rglob("*.lean"))
    if {p.relative_to(base).as_posix() for p in upstream} != provenance(archive):
        raise SystemExit("Changed inventory of the earlier proof layers")
    client = [*sorted(CLIENT.glob("PC141*.lean"))]
    for folder in ("limits", "free", "probe", "examples"):
        client.extend(sorted((CLIENT / folder).glob("PC141*.lean")))
    client.append(CLIENT / "probe/StressRows.lean")
    modules = {p.stem: p for p in [*upstream, *client]}
    if len(modules) != len(upstream) + len(client) or len(upstream) != 587 or len(client) != 23:
        raise SystemExit("Missing or repeated application modules")
    added = observations()
    if modules.keys() & added.keys():
        raise SystemExit("Repeated module name")
    paths = set()
    for folder, dirs, files in os.walk(CLIENT):
        dirs[:] = sorted(set(dirs) - {".git", ".build", ".work", ".lake"})
        paths.update(Path(folder) / f for f in files if f.endswith(".lean"))
    other = paths - set(modules.values()) - set(added.values()) - {
        VER / "Replay.lean", VER / "LayerChecks.lean", VER / "Forwarding.lean",
        VER / "Reuse.lean", CLIENT / "audit/Audit.lean", OBSERVATION_CONTRACT,
    } - {p for p, _ in CONTRACTS + layer_contracts()}
    if other:
        raise SystemExit(f"Unlisted Lean sources: {sorted(other)}")
    for path in [*modules.values(), *added.values(), OBSERVATION_CONTRACT, VER / "Reuse.lean", *(p for p, _ in CONTRACTS + layer_contracts())]:
        match = FORBIDDEN.search(path.read_text(encoding="utf-8"))
        if match:
            raise SystemExit(f"Unexpected proof marker {match[0]} in {path}")
    return modules, {p.stem for p in client}


def check_earlier_graph(core, app, clients):
    """Allow only the general tensor modules in the reviewed extraction list."""
    earlier = {m: p for m, p in app.items() if m not in clients}
    observed = {m: [d for d in core.IMPORT.findall(p.read_text()) if d.startswith("TensorWightman.")]
                for m, p in earlier.items()}
    observed = {m: deps for m, deps in observed.items() if deps}
    allowed = json.loads((VER / "tensor-pin.json").read_text())["earlier_imports"]
    core.require(observed == allowed, "Changed the list of shared theorem imports")
    core.order(earlier, allowed={d for deps in allowed.values() for d in deps})


def inputs(modules):
    return sorted({*modules.values(), *observations().values(), OBSERVATION_CONTRACT,
                   *(p for p, _ in CONTRACTS + layer_contracts()),
                   CLIENT / "lean-toolchain", VER / "combined.py", VER / "dependency.py",
                   VER / "Replay.lean",
                   VER / "LayerChecks.lean", VER / "Forwarding.lean", VER / "upstream.json",
                   VER / "tensor-pin.json", VER / "Reuse.lean",
                   CLIENT / "lakefile.toml", CLIENT / "lake-manifest.json", VER / "lake_graph.py"})


def main():
    location = argparse.ArgumentParser(add_help=False)
    location.add_argument("--tensor-root", type=Path, default=package.TENSOR,
                        help="confirm the pinned Git package used by Lake")
    preliminary, _ = location.parse_known_args()
    parser = argparse.ArgumentParser(parents=[location], description=__doc__)
    parser.add_argument("--archive", type=Path, help="also check the original 4.12.0 Wightman ZIP")
    parser.add_argument("--name", choices=["full"], default="full", help=argparse.SUPPRESS)
    tensor = preliminary.tensor_root.resolve()
    if tensor != package.TENSOR.resolve():
        parser.error("The tensor root must match the package selected by Lake")
    core = package.load_driver()
    core.options(parser)
    parser.add_argument("--quick", action="store_true",
                        help="replay clients only, trusting the compiled libraries")
    args = parser.parse_args()
    if (args.save or args.match) and (args.through != "all" or args.quick):
        parser.error("--save and --match require the complete combined replay and contracts")
    inst = package.installation(core, args)
    print(inst.version, flush=True)
    tw, tg = core.tensor_sources()
    code = core.fingerprint(tensor, core.tensor_inputs(tw))
    revision = package.validate(core, tensor, code)
    app, clients = sources(args.archive)
    before = core.fingerprint(CLIENT, inputs(app))
    core.require(len(tw) == 299 and not tw.keys() & app.keys(), "Wrong tensor module inventory")
    check_earlier_graph(core, app, clients)
    ag = core.order(app, allowed=set(tw))
    extra = observations()
    og = core.order(extra, allowed=tw.keys() | app.keys())
    tlib, compiled = core.build(inst, tensor, core.TENSOR_OUT, tw, tg, args.resume)
    out, base = core.build(inst, CLIENT, CLIENT / ".build/verify", app, ag, args.resume,
                           libs=[tlib], prior=compiled)
    obs, _ = core.build(inst, CLIENT, CLIENT / ".build/observations", extra, og, args.resume,
                        libs=[out, tlib], prior=base)
    if args.through == "compile":
        return
    libs = [obs, out, tlib]
    targets = ([m for m in ag if m in clients] if args.quick else [*tg, *ag]) + list(og)
    print(f"Replaying {len(targets)} modules in the kernel", flush=True)
    tools = CLIENT / ".build/verify/tools"
    tools.mkdir(exist_ok=True, parents=True)
    for helper in ("LayerChecks", "Forwarding"):
        inst.command(["--root=verification", "-o", tools / (helper + ".olean"),
                      "verification/" + helper + ".lean"], [], cwd=CLIENT)
    replay = inst.command(["--run", "verification/Replay.lean", *targets], [tools, *libs],
                          cwd=CLIENT, capture=True)
    lines = replay.splitlines()
    transfers = sorted(s.removeprefix("Link\t") for s in lines if s.startswith("Link\t"))
    links = "\n".join([COLUMNS, *transfers]) + "\n"
    replay = "\n".join(s for s in lines if not s.startswith("Link\t"))
    core.check_result(replay, "Adapter kernel replay passed")
    core.require(f"Project modules including the root {len(targets)}" in replay.splitlines(), replay)
    core.require("Verified 163 named theorems and checked dependency paths" in replay.splitlines(),
                 "Incomplete application proof checks")
    core.require("Observation proof paths 12" in replay.splitlines(),
                 "Incomplete checks of the observation and stability proofs")
    if not args.quick:
        check_links(links)
        core.require("Earlier layers 677 name checks, 976 theorem checks, 120 paths, "
                     "2255 required, 800 excluded" in replay.splitlines(),
                     "Incomplete checks of the earlier layers")
        core.require("Heat and translation paths 9" in replay.splitlines(),
                     "Missing checks of the Euclidean displacement proofs")
        core.require("Free scalar witness paths 3" in replay.splitlines(),
                     "Missing checks of the common scalar witness")
        core.require("Application specializations 8 paths" in replay.splitlines(),
                     "Missing specializations of the library results")
        core.require("Coordinate and covariance paths 17" in replay.splitlines(),
                     "Missing coordinate and covariance checks")
        core.require("Cutoff and density paths 8" in replay.splitlines(),
                     "Missing cutoff or totality checks")
        core.require("Schwartz space Baire paths 3" in replay.splitlines(),
                     "Missing uniform boundedness checks")
        core.require("Library paths 16 roots, 680 required, 80 extra exclusions" in replay.splitlines(),
                     "Incomplete checks of the shared proofs")
    if args.through == "kernel":
        return
    reuse = VER / "Reuse.lean"
    expected = len(re.findall(r"^example\b", reuse.read_text(), re.MULTILINE))
    core.require(expected == 73 and reuse.read_text().count(":= rfl") == expected,
                 "Changed the set of compatibility checks")
    output = inst.command([str(reuse.relative_to(CLIENT))], libs, cwd=CLIENT, capture=True)
    heat = check_contract(output, reuse, 9) + "\n"
    print("Verified 9 axiom reports for heat and translations", flush=True)
    print(f"Checked {expected} definitional equalities", flush=True)
    earlier = layer_contracts()
    layers = [f"PC-141 SHA-256 {before}", "Layer axiom reports 944"]
    for p, n in earlier:
        layers.extend([f"Checking {p.relative_to(CLIENT)}", contract_report(inst, libs, p, n)])
    layer_text = "\n".join(layers) + "\n"
    print(f"Verified {sum(n for _, n in earlier)} earlier axiom reports", flush=True)
    results = [contract_report(inst, libs, p, n) for p, n in CONTRACTS]
    extra_report = contract_report(inst, libs, OBSERVATION_CONTRACT, OBSERVATION_COUNT)
    print(f"Verified {OBSERVATION_COUNT} observation axiom reports", flush=True)
    core.require(code == core.fingerprint(tensor, core.tensor_inputs(core.tensor_sources()[0])),
                 "Changed tensor inputs")
    core.require(before == core.fingerprint(CLIENT, inputs(sources()[0])), "Changed application inputs")
    print(f"Verified {sum(n for _, n in CONTRACTS)} public axiom reports", flush=True)
    if args.save or args.match:
        core.require(package.validate(core, tensor, code) == revision, "Dependency changed")
        reports = [inst.toolchain, f"Mathlib {inst.pins['mathlib']}",
                   f"Tensor Wightman SHA-256 {code}", f"PC-141 SHA-256 {before}",
                   f"Provenance SHA-256 {ORIGINAL}", f"Tensor Wightman commit {revision}",
                   f"Definitional equalities {expected}",
                   "Heat and translation axiom reports 9",
                   f"Heat reports SHA-256 {sha256(heat.encode()).hexdigest()}",
                   f"Library paths SHA-256 {sha256(links.encode()).hexdigest()}",
                   f"Modules in dependency order, {len(tw)} tensor, {len(app)-len(clients)} earlier, "
                   f"{len(clients)} client, {len(extra)} observations", replay,
                   f"Observation axiom reports {OBSERVATION_COUNT}",
                   "Observation reports SHA-256 " + sha256((extra_report + "\n").encode()).hexdigest(),
                   f"Earlier reports SHA-256 {sha256(layer_text.encode()).hexdigest()}",
                   f"Public axiom reports {sum(n for _, n in CONTRACTS)}", *results]
        for file, lines in (
            ("heat-checks.txt", heat.splitlines()), ("library-paths.tsv", links.splitlines()),
            ("observation-checks.txt", extra_report.splitlines()),
            ("layer-checks.txt", layer_text.splitlines()), ("combined-checks.txt", reports),
        ):
            core.finish_report(VER / file, lines, args)


if __name__ == "__main__":
    main()

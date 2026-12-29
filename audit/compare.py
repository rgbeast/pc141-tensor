#!/usr/bin/env python3
"""Compare two separately verified PC-141 source trees without modifying either build."""

from __future__ import annotations
import argparse
import collections
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CLIENT = HERE.parent
sys.path.insert(0, str(CLIENT / "verification"))
import combined
from dependency import TENSOR, installation, load_driver, validate

build = load_driver()

def library(name):
    if name.startswith("SpinGap.Pilot."):
        return "TensorWightman.QFT." + name.removeprefix("SpinGap.Pilot.")
    build.require(name.startswith("SpinGap."), f"Unexpected source name {name}")
    return "TensorWightman." + name.removeprefix("SpinGap.")


def bindings():
    """Locations of non-exported names in the pre-extraction source."""
    lines = (HERE / "bindings.tsv").read_text().splitlines()
    build.require(lines[0] == "mode\tmodule\tnamespace\tnames", "Changed binding columns")
    groups = {"abbrev": {}, "member": {}, "instance": {}, "delegate": {}}
    seen = set()
    for line in lines[1:]:
        mode, mod, ns, words = line.split("\t")
        build.require(mode in groups and words.split(), f"Invalid binding {line}")
        for word in words.split():
            name = ns + "." + word
            build.require(name not in seen and "." not in word, f"Repeated or invalid name {name}")
            groups[mode][name] = mod
            seen.add(name)
    return groups


# These seven theorems keep the application's signatures. Six use
# the physical evolution or the equivalent multiplier. Spatial
# translation preserves an additional stress argument for callers.
SYSTEM = "SpinGap.Pilot.Wightman.System."
MULTIPLET = "SpinGap.Pilot.Wightman.Multiplet."
TRANSPORT = {SYSTEM + "shift": library(SYSTEM + "shift"),
             MULTIPLET + "heat_vacuum": "TensorWightman.QFT.Last.Data.heat_vacuum"}
TRANSPORT.update({MULTIPLET + n: library(MULTIPLET + n)
                  for n in ("state_shift", "strict_shift", "os_shift", "os_time", "os_space")})

def related():
    """Other names established by comparing the actual definitions and their users."""
    rows = (HERE / "related.tsv").read_text().splitlines()
    build.require(rows[0] == "mode\tmodule\tkind\tname\tlibrary", "Changed correspondence columns")
    found = {}
    for row in rows[1:]:
        mode, mod, kind, source, target = row.split("\t")
        build.require(source not in found and source.startswith(("SpinGap.", "PC141.Tensor."))
                      and target.startswith("TensorWightman.") and mode in {"forward", "specialize"}
                      and kind in {"definition", "theorem"}, f"Invalid correspondence {row}")
        found[source] = (target, mode, mod, kind)
    counts = collections.Counter((mode, k) for _, mode, _, k in found.values())
    build.require(counts == {("forward", "definition"): 14, ("forward", "theorem"): 8,
                             ("specialize", "definition"): 13, ("specialize", "theorem"): 22},
                  "Changed correspondence coverage")
    return found


RELATED = related()
ADDITIONAL = {s: t for s, (t, mode, _, _) in RELATED.items() if mode == "forward"}
SPECIALIZED = {s: t for s, (t, mode, _, _) in RELATED.items() if mode == "specialize"}
BINDINGS = bindings()
DELEGATES = {n: library(n) for n in BINDINGS["delegate"]}
# Generated code required for the comparison of six recursive definitions.
# The subtotals for imported source declarations exclude these helpers.
RECURSION = {"SpinGap.Pilot." + name + "." + suffix
             for name in ("Lists.Cut.atLength", "Lists.Cut.join", "Lists.Cut.pieces",
                          "Lists.Cut.fuse", "Reconstruction.Original.product",
                          "Wightman.System.wordMap")
             for suffix in ("_f", "match_1")}
RECURSION.update("SpinGap.Pilot.Lists.Cut." + name
                 for name in ("rec", "casesOn", "below", "brecOn", "brecOn.go"))


def recursion(names):
    """The indexed type has its own constructors. The other 42 use mk."""
    records = {n.removesuffix(".mk") for n in names if n.endswith(".mk")}
    build.require(len(records) == 42 and records <= names.keys(), "Missing shared record types")
    return RECURSION | {n + ".rec" for n in records}


# Pin the complete set of earlier statements needing original generated
# proof bodies. All client and public consumer signatures pass directly.
EARLIER_HELPERS = {
    "SpinGap.Pilot.Covariance.event_orthogonal",
    "SpinGap.Pilot.Covariance.event_map",
    "SpinGap.Pilot.ChargeBoundary.reading_limit",
    "SpinGap.Pilot.Last.Law.cross_wave",
    "SpinGap.Pilot.Last.modes_total",
}
DELEGATE_HELPERS = {
    "SpinGap.Pilot.Last.Law.cross_wave",
    "SpinGap.Pilot.Last.modes_total",
    "SpinGap.Pilot.Wightman.System.holomorphic",
}
# A type or a rule can mention a local auxiliary proof, just as a field can.
# Check the full original expression after expanding its proof constants.
SHARED_RULE_HELPERS = {
    "SpinGap.Cone.Family.rec", "SpinGap.Pilot.Joint.Control.rec",
    "SpinGap.Pilot.Last.Motion.rec", "SpinGap.Pilot.Wightman.FieldsOn.rec",
    "SpinGap.Pilot.Wightman.System.WordMap.rec", "SpinGap.Pilot.Wightman.System.rec",
}
LOCAL_RULE_HELPERS = {
    "SpinGap.Pilot.Fields.Inputs.rec", "SpinGap.Pilot.Pair.Data.rec",
    "SpinGap.Vacuum.Blocks.rec", "SpinGap.Vacuum.FourierData.rec",
    "SpinGap.Vacuum.Input.rec", "SpinGap.Vacuum.Readings.rec",
}


def recursion_status(name, signature, rule):
    """Pin where the kernel comparison requires the original helper proofs."""
    if name in RECURSION:
        return signature == rule == "identical"
    if name in SHARED_RULE_HELPERS | LOCAL_RULE_HELPERS:
        return signature == "inlined-defeq" and rule in {"inlined-identical", "inlined-defeq"}
    return signature in {"identical", "defeq"} and rule in {"identical", "defeq"}


def compare_contracts(previous, old, baseline):
    """Pin the old inputs and compare the full consumer sources and client paths."""
    contracts = combined.CONTRACTS + combined.layer_contracts()
    files = {p.relative_to(CLIENT) for p, _ in contracts}
    files.update(map(Path, ("verification/LayerChecks.lean", "verification/upstream.json",
                            "lean-toolchain")))
    inputs = set(old.values()) | {previous / p for p in files}
    inputs.update((previous / "verification/combined.py", previous / "verification/Replay.lean"))
    build.require(build.fingerprint(previous, inputs) == baseline["proof_inputs_sha256"],
                  "Changed verification input in the baseline")
    for file in sorted(files):
        build.require((previous / file).read_bytes() == (CLIENT / file).read_bytes(),
                      f"Changed independent consumer or path specification {file}")

    def client_paths(edition):
        source = (edition / "verification/Replay.lean").read_bytes()
        start = source.index(b"def endpoints")
        return source[start:source.index(b"\n  unless quick do\n", start)]

    build.require(client_paths(previous) == client_paths(CLIENT),
                  "Changed endpoints, kernel replay or client proof paths")
    print(f"Matched all {len(contracts)} consumers, the layer lists and the client path checks")


def checkpoints(install, lib, paths, graph, prior=""):
    """Read the same source, dependency and object keys as the verified build."""
    keys = {}
    for m, deps in graph.items():
        entry = lib.parent.parent / "checkpoints" / (m + ".json")
        cached = json.loads(entry.read_text())
        source = sha256(paths[m].read_bytes()).hexdigest()
        expected = build.key([install.id, prior, m, source, [keys[d] for d in deps]])
        build.require(cached["inputs"] == expected and
                      cached["outputs"] == build.fingerprint(lib, build.parts(lib, m)),
                      f"Stale source or object for {m}. Rerun the full verification first.")
        keys[m] = build.key(cached)
    return build.key(keys)


def explicit_exports(app):
    names = {}
    for mod, path in app.items():
        for ns, items in re.findall(r"^export\s+(TensorWightman[.\w]*)\s*\(([^)]*)\)",
                                    path.read_text(), re.M):
            for term in items.split():
                new = ns + "." + term
                old = new.replace("TensorWightman.QFT", "SpinGap.Pilot").replace("TensorWightman", "SpinGap")
                build.require(old not in names, f"Duplicate export {old}")
                names[old] = (new, mod)
    return names


def exported(app):
    names = explicit_exports(app)
    for mode, table in BINDINGS.items():
        for old, mod in table.items():
            build.require(old not in names and mod in app, f"Invalid binding {old} in {mod}")
            if mode != "delegate":
                names[old] = (library(old), mod)
    for member in BINDINGS["member"]:
        parent = member.rsplit(".", 1)[0]
        build.require(parent in names, f"Method on an unshared type {member}")
    build.require(not recursion(names).intersection(names), "Counted compiler helpers as source names")
    return names


def roots(graph):
    return sorted(graph.keys() - {d for deps in graph.values() for d in deps})


def legacy_names(graph):
    """Emit only import and export commands for optional older qualified spellings."""
    lines = ["module", "", *(f"public import {m}" for m in roots(graph)), "",
             "/- Earlier application names for members of the shared library types.",
             "Generated by audit/compare.py --emit-names from audit/bindings.tsv. -/",
             "public section", ""]
    methods = collections.defaultdict(list)
    for n in sorted(BINDINGS["member"].keys() | BINDINGS["instance"].keys()):
        parent, _, suffix = n.rpartition(".")
        methods[parent].append(suffix)
    for namespace, suffixes in sorted(methods.items()):
        lines.append(f"namespace {namespace}")
        for start in range(0, len(suffixes), 6):
            items = " ".join(suffixes[start:start + 6])
            lines.append(f"export {library(namespace)} ({items})")
        lines.extend((f"end {namespace}", ""))
    return "\n".join(lines)


def verify_exports(install, app, graph, libs, folder):
    """Elaborate cross-package name lookups as external consumers."""
    output = folder / "ExportChecks.lean"
    leaves = roots(graph)
    # A split module tests the public surface without importing private data.
    checks = ["module", "", *(f"import {m}" for m in leaves)]
    exports = explicit_exports(app)
    names = exports.keys() | BINDINGS["abbrev"].keys() | DELEGATES.keys()
    for old in sorted(names):
        checks.append(f"example : @{old} = @{library(old)} := rfl")
    for old, new in sorted(ADDITIONAL.items()):
        checks.append(f"example : @{old} = @{new} := rfl")
    output.write_text("\n".join(checks) + "\n")
    result = install.command([output], libs, cwd=CLIENT, capture=True)
    build.require(not result, f"Unexpected output from the external consumer\n{result}")
    print(f"Checked {len(exports)} exports, {len(BINDINGS['abbrev'])} data aliases "
          f"{len(DELEGATES)} proof names and {len(ADDITIONAL)} further names from a separate consumer")

    # An opt-in module restores qualified spellings which need not resolve
    # after an inductive type has moved. Compile and import the actual output.
    optional = folder / "names"
    optional.mkdir(exist_ok=True)
    source = optional / "PC141Names.lean"
    source.write_text(legacy_names(graph))
    result = install.command(["--root=" + str(optional), "-o", source.with_suffix(".olean"), source],
                             libs, cwd=CLIENT, capture=True)
    build.require(not result, f"Unexpected output from the name module\n{result}")
    consumer = optional / "NameChecks.lean"
    lookups = ["module", "", "import PC141Names", ""]
    all_names = names | BINDINGS["member"].keys() | BINDINGS["instance"].keys()
    build.require(all_names == exported(app).keys() | DELEGATES.keys(),
                  "Incomplete set of qualified lookups")
    for n in sorted(all_names):
        lookups.append(f"example : @{n} = @{library(n)} := rfl")
    for old, new in sorted(ADDITIONAL.items()):
        lookups.append(f"example : @{old} = @{new} := rfl")
    consumer.write_text("\n".join(lookups) + "\n")
    result = install.command([consumer], [optional, *libs], cwd=CLIENT, capture=True)
    build.require(not result, f"Unexpected output from the compatibility consumer\n{result}")
    print(f"Checked {len(all_names) + len(ADDITIONAL)} earlier names via import PC141Names")


def reachable(edges, roots):
    todo, seen = list(roots), set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges.get(name, ()))
    return seen


def listed():
    code = (CLIENT / "verification/Replay.lean").read_text().split("def endpoints", 1)[1].split("def readProject", 1)[0]
    clients = set(re.findall(r"`(PC141[.\w]+)", code))
    earlier = {n for p, _ in combined.layer_contracts()
               for n in re.findall(r"^#print axioms\s+(\S+)", p.read_text(), re.M)}
    build.require(len(clients) == 163 and len(earlier) == 944, "Missing listed results")
    return clients, earlier


def contract_names():
    entries = {n for path, _ in combined.CONTRACTS
               for n in re.findall(r"^#print axioms\s+(\S+)", path.read_text(), re.M)}
    build.require(len(entries) == 72, "Changed the public reports")
    return entries


def write_report(save, file, rows):
    text = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if save is not None:
        build.require(file not in save, f"Repeated audit table {file}")
        save[file] = text
    else:
        build.require((HERE / file).read_text() == text, f"Changed audit report {file}")


def source_headers(modules):
    """Heuristic for separating explicitly named declarations from generated ones."""
    header = re.compile(
        r"^(?:@\[[^\]]+\] +)?(?:(?:local|private|protected|noncomputable) +)?"
        r"(?:opaque|lemma|theorem|def|abbrev|structure|inductive|instance|alias) +([\w.₀₁₂₃']+)",
        re.M)
    return {m: set(header.findall(p.read_text())) for m, p in modules.items()}


def has_header(tokens, module, name):
    return module in tokens and any(name.endswith("." + word) for word in tokens[module])


def check_reeh_paths(edges, names):
    """Compare a one-name substitution with the complete library proof paths."""
    roots = ["Spectrum.reeh_schlieder", "verification", "original_charge", "Current.exact_criterion",
             "Current.ward", "Current.gap", "Current.operator_gap", "Current.edges",
             "Base.gap", "Base.edges"]
    prefix = "SpinGap.Pilot.Reeh."
    for term, step, tests in [("Propagates.everywhere", "cones_span", roots),
                              ("piece_limit", "response_center", roots[2:]),
                              ("wave_test", "term_summable", roots[2:])]:
        candidate = prefix + term
        replacement = "TensorWightman.QFT.Reeh." + term
        build.require(candidate in edges and replacement in edges and
                      (candidate in names or candidate in DELEGATES),
                      f"Review changed Reeh comparison for {term}")
        build.require(library(prefix + step) in reachable(edges, [replacement]),
                      f"Missing library step {step} through {term}")
        redirected = edges.copy()
        redirected[candidate] = {replacement}
        for test in tests:
            start = [prefix + test]
            build.require(prefix + step in reachable(edges, start) and
                          prefix + step not in reachable(redirected, start),
                          f"Review the path from {test} through {term} to {step}")
        print(f"Checked library route {term} through {step} for {len(tests)} baseline roots")


# Require both a recognized generated suffix and a selected parent.
# An equation lemma can be generated in a different module than its parent.
GENERATED = {"eq_1", "eq_2", "eq_3", "eq_4", "eq_def", "eq", "match_1", "congr_simp", "noConfusion",
             "noConfusionType", "rec", "recOn", "casesOn", "sizeOf_spec", "ctorIdx",
             "inj", "injEq", "elim", "below", "ctorElim", "ctorElimType", "brecOn",
             "brecOn.go", "brecOn.eq"}


def generated_parent(name, selected):
    for length in (1, 2):
        parts = name.rsplit(".", length)
        if len(parts) > length and parts[0] in selected and ".".join(parts[1:]) in GENERATED:
            return parts[0]
    return None


def analyze_overlap(raw, names, clients, old, save):
    tokens = source_headers(old)
    local_types = {}
    entries, edges, modules, users = {}, {}, {}, collections.defaultdict(set)
    for row in raw:
        (mod, n, kind, active, othermod, other, otherkind, typ, val,
         selected_type, selected_body, type_deps, deps) = row.split("\t")
        modules[n] = mod
        edges[n] = set(deps.split("|")) if deps else set()
        for dep in edges[n]:
            users[dep].add(n)
        if other != "-" and (active == "true" or n in names):
            entries[n] = (mod, kind, othermod, other, otherkind, typ, val, selected_type, selected_body)
            local_types[n] = set(type_deps.split("|")) - {""}
            build.require(local_types[n] <= edges[n], f"Untracked type reference at {n}")
    check_reeh_paths(edges, names)
    any_client = reachable(edges, clients)
    main = reachable(edges, ["PC141.Tensor.from_distributions"])
    build.require(clients <= modules.keys(), "Missing endpoints from overlap graph")
    build.require(names.keys() <= entries.keys(), f"Unmatched exports {names.keys() - entries.keys()}")
    checks = (CLIENT / "verification/Replay.lean").read_text() + (
        CLIENT / "verification/LayerChecks.lean").read_text()
    guards = set(re.findall(r"\x60(SpinGap[.\w]+)", checks))

    def remaining(refs):
        return ",".join(sorted(d for d in refs if d.startswith("SpinGap.") and d not in names)) or "-"

    matched = {"identical", "defeq"}
    counts = collections.Counter()
    selected = names.keys() | DELEGATES.keys() | TRANSPORT.keys()
    rows = [("source", "name", "kind", "library", "candidate", "target_kind", "type",
             "value", "direct_users", "direct_user_modules", "from_distributions",
             "any_client_endpoint", "decision", "selected_type", "selected_body", "in_verifier",
             "source_header", "type_inputs", "additional_value_inputs", "generated_parent")]
    for n, details in sorted(entries.items()):
        mod, kind, othermod, other, otherkind, typ, val, selected_type, selected_body = details
        parent = None
        if n in names:
            build.require(names[n] == (other, mod), f"Export differs from the baseline at {n}")
            decision = "shared"
        elif n in DELEGATES:
            build.require(mod == BINDINGS["delegate"][n] and other == DELEGATES[n], f"Unexpected destination of {n}")
            decision = "delegate"
        elif n in TRANSPORT:
            build.require(other == TRANSPORT[n] and kind == otherkind == "theorem",
                          f"Unexpected displacement theorem {n}")
            decision = "transport"
        else:
            parent = generated_parent(n, selected)
            build.require(parent and not has_header(tokens, mod, n),
                          f"Unreviewed declaration {n} in {mod}")
            decision = "generated"
        counts[decision] += 1
        cols = sorted({modules[d] for d in users[n]})
        rows.append((mod, n, kind, othermod, other, otherkind, typ, val, len(users[n]),
                     ",".join(cols), int(n in main), int(n in any_client), decision,
                     selected_type, selected_body, int(n in guards), int(has_header(tokens, mod, n)),
                     remaining(local_types[n]),
                     remaining(edges[n] - local_types[n]) if kind == "definition" else "-",
                     parent or "-"))
    compatible = matched | {"expanded-identical", "expanded-defeq"}
    failed = [(row[1], row[13], row[14]) for row in rows[1:] if row[12] in {"shared", "delegate"}
              and (row[2] != row[5] or row[13] not in compatible
                   or (row[2] == "definition" and row[14] not in compatible))]
    build.require(not failed, f"Unverified library replacements {failed}")
    build.require(counts["delegate"] == len(DELEGATES), "Missing forwarded proofs")
    build.require(counts["transport"] == len(TRANSPORT) - 1,
                  "Unexpected number of transport pairs under namespace substitution")
    build.require(counts["generated"] == 674 and sum(int(row[16]) for row in rows[1:]) == 2098,
                  "Unexpected generated or explicit comparison inventory")
    print("Candidate inventory", dict(counts))
    print("Shared names reached by any client", len(any_client.intersection(names)))
    print("Shared names reached by from_distributions", len(main.intersection(names)))
    write_report(save, "overlap.tsv", rows)
    direct = collections.Counter()
    for row in rows[1:]:
        mod, _, kind, lib = row[:4]
        direct[(lib, mod, row[12], kind)] += 1
    groups = [("library", "source", "decision", "kind", "declarations")]
    groups.extend((*group, number) for group, number in sorted(direct.items()))
    write_report(save, "groups.tsv", groups)


def analyze_compare(raw, changes, clients, earlier, save):
    helpers = recursion(changes)
    contracts = contract_names()
    checks, users, trace = {}, set(), {}
    shared_targets = {v[0] for v in changes.values()}
    known_targets = (shared_targets | set(DELEGATES.values()) | set(TRANSPORT.values())
                     | set(ADDITIONAL.values()) | set(SPECIALIZED.values()))
    adapters = {"PC141.Tensor." + name for name in [
        "words", "labels", "frame", "axis", "conditions", "components", "action", "theory", "fields",
        "Free.lorentz", "Free.functionals", "Free.conditions", "vacuum", "cyclic",
        "Free.scalarWord", "Free.scalarTest", "Excited", "massWindow", "energyWindow"]}
    for row in raw:
        mod, old, new, kind, verdict, body = row.split("\t")
        if mod == "reach":
            build.require(old in changes and changes[old][0] == new and old not in trace,
                          f"Unexpected reachability record for {old}")
            trace[old] = (new, kind, int(verdict == "true"), int(body == "true"))
            continue
        if mod == "user":
            if kind in known_targets:
                users.add((kind, old, new, verdict))
            continue
        if old in TRANSPORT:
            build.require(old not in checks and new == old and kind == "theorem" and
                          verdict in {"identical", "defeq"}, f"Changed application type in {row}")
            checks[old] = ("transport", mod, old, new, kind, verdict, "-")
            continue
        if old in helpers:
            actual = "recursor" if old.endswith(".rec") else "definition"
            build.require(old not in checks and new == library(old) and kind == actual and
                          recursion_status(old, verdict, body), f"Changed recursion in {row}")
            checks[old] = ("recursion", mod, old, new, kind, verdict, body)
            continue
        if old in RELATED:
            _, _, module, declared_kind = RELATED[old]
            build.require((mod, kind) == (module, declared_kind) and old == new and old not in checks,
                          f"Unexpected declaration for {old}")
        if (old in clients or old in earlier or old in changes or old in adapters or
                old in DELEGATES or old in contracts or old in RELATED):
            group = ("client" if old in clients else "earlier" if old in earlier else
                     "adapter" if old in adapters else "delegate" if old in DELEGATES else
                     "contract" if old in contracts else "related" if old in RELATED else "shared")
            expected = changes[old][0] if old in changes else old
            build.require(new == expected, f"Wrong target {new} for {old}")
            keep_value = old in adapters or old in RELATED
            checks[old] = (group, mod, old, new, kind, verdict, body if keep_value else "-")
    build.require(TRANSPORT.keys() <= checks.keys(), "Missing application displacement result")
    build.require(helpers <= checks.keys(), f"Missing recursion checks {helpers - checks.keys()}")
    public = clients | earlier | adapters | set(DELEGATES) | contracts
    build.require(public <= checks.keys(), f"Missing comparison {public - checks.keys()}")
    unusual = {n: checks[n][5] for n in public if checks[n][5] not in ("identical", "defeq")}
    inlined = EARLIER_HELPERS | DELEGATE_HELPERS
    build.require(EARLIER_HELPERS == inlined & earlier and
                  DELEGATE_HELPERS == inlined & DELEGATES.keys() and
                  inlined.isdisjoint(contracts | clients | adapters),
                  "Unexpected dependencies on earlier proof helpers")
    expected_inlining = {n: "inlined-defeq" for n in inlined}
    build.require(unusual == expected_inlining, f"Review changed public types {unusual}")
    bodies = {n: checks[n][6] for n in adapters if checks[n][4] == "definition"}
    values = {"identical", "defeq", "inlined-identical", "inlined-defeq"}
    build.require(len(bodies) == 17 and set(bodies.values()) <= values,
                  f"Changed data in a public adapter {bodies}")
    print("Adapter definitions", dict(collections.Counter(bodies.values())))
    for n, (_, mode, _, kind) in RELATED.items():
        build.require(n in checks and checks[n][5] in values and
                      (kind == "theorem" or checks[n][6] in values),
                      f"Changed {mode} declaration {n}")
    verified = {"identical", "defeq", "expanded-identical", "expanded-defeq"}
    mismatch = {n: row[5] for n, row in checks.items() if n in changes and row[5] not in verified}
    build.require(not mismatch, f"Changed library targets in the new environment {mismatch}")
    for group in ("client", "earlier", "adapter", "delegate", "contract", "shared", "recursion", "transport", "related"):
        print(group, dict(collections.Counter(row[5] for row in checks.values() if row[0] == group)))
    rows = [("group", "module", "before", "after", "kind", "type", "value")]
    rows.extend(sorted(checks.values()))
    write_report(save, "types.tsv", rows)
    write_report(save, "users.tsv", [("target", "consumer_module", "consumer", "use")] + sorted(users))
    targets = {n for n, _, _, _ in users}
    direct = {(source, target) for target, _, source, mode in users if mode in {"forward", "body"}}
    exact = {(source, target) for target, _, source, mode in users if mode == "forward"}
    aliases = {(n, library(n)) for n in BINDINGS["abbrev"]}
    expected_calls = aliases | set(DELEGATES.items()) | set(ADDITIONAL.items())
    build.require(expected_calls <= exact, f"Nontrivial adapter bodies {expected_calls - exact}")
    build.require(set(DELEGATES.items()) <= direct,
                  f"Missing direct delegation {set(DELEGATES.items()) - direct}")
    build.require(set(SPECIALIZED.items()) <= direct,
                  f"Missing specialization {set(SPECIALIZED.items()) - direct}")
    build.require(set(TRANSPORT.items()) <= direct,
                  f"Missing displacement proof {set(TRANSPORT.items()) - direct}")
    build.require(changes.keys() <= checks.keys(), f"Uncompared exports {changes.keys() - checks.keys()}")
    retained = {n for n, row in trace.items() if row[1] == "retained"}
    expected = set(BINDINGS["abbrev"])
    build.require(trace.keys() == changes.keys() and retained == expected, "Changed set of aliases")
    print("Removed original names", len(trace) - len(retained), "data aliases", len(retained))
    print("After sharing, reached from the main theorem", sum(row[2] for row in trace.values()))
    print("After sharing, reached from any client result", sum(row[3] for row in trace.values()))
    usage = [("source", "library", "original", "from_distributions", "any_client_endpoint", "direct")]
    usage.extend((name, *row, int(row[0] in targets)) for name, row in sorted(trace.items()))
    write_report(save, "reach.tsv", usage)
    print("Shared names with a direct use from PC-141", len(targets & shared_targets))
    print("Checked exact applications for", len(DELEGATES), "proofs and", len(aliases), "data aliases")
    print("Further correspondences", len(ADDITIONAL), "exact and", len(SPECIALIZED), "specialized")


# Classify constants of the original application independently of the
# library overlap. A generated equation may live in a module other than
# its parent. The six internal recursion functions have a separate test.
ANONYMOUS = "SpinGap.Operator.instIsFiniteMeasureIntervalLengthMeasure"
RETAINED = {"written": 5414, "member": 644, "constructor": 142, "recursor": 139, "instance": 1}


def compare_retained(raw, old, current, changes, save):
    """Check the full inventory of noninternal SpinGap and PC141 names."""
    edited = {m for m in current if current[m].read_bytes() != old[m].read_bytes()}
    tokens = source_headers(old)
    data = {}
    for line in raw:
        module, n, after, kind, status, value = line.split("\t")
        if module not in tokens or not n.startswith(("SpinGap.", "PC141.")):
            continue
        if n in RECURSION and n.endswith("._f"):
            continue
        entry = (module, after, kind, status, value)
        if n in data:
            build.require(data[n][1:] == entry[1:], f"Inconsistent repeated name {n}")
            entry = min(data[n], entry)
        data[n] = entry
    parents = {n for n, row in data.items() if row[2] == "inductive"}
    build.require(len(data) == 10883 and changes.keys() <= data.keys() and len(parents) == 182,
                  "Changed original SpinGap or PC141 inventory")
    kept = {}
    pending = {}
    for n, (module, after, kind, status, value) in data.items():
        if n in changes:
            continue
        parent, _, suffix = n.rpartition(".")
        if has_header(tokens, module, n):
            origin = "written"
        elif kind == "constructor":
            origin = "constructor"
        elif kind == "recursor" and parent not in changes:
            origin = "recursor"
        elif parent in parents and suffix not in GENERATED:
            origin = "member"
        elif n == ANONYMOUS:
            origin = "instance"
        else:
            pending[n] = (module, n, kind)
            continue
        build.require(n == after, f"Unexpected renaming at {n}")
        kept[n] = (module, n, kind, status, value, int(module in edited), origin)
    build.require(collections.Counter(r[6] for r in kept.values()) == RETAINED,
                  "Changed classification of retained names")
    selected = changes.keys() | kept.keys()
    generated = []
    for n, entry in pending.items():
        parent = generated_parent(n, selected)
        build.require(parent, f"No source name for compiler declaration {n}")
        generated.append((*entry, parent))
    build.require(len(generated) == 2360, "Changed number of generated declarations")
    build.require(RELATED.keys() | DELEGATES.keys() | TRANSPORT.keys() <= kept.keys(),
                  "Missing retained correspondence")
    good = {"identical", "defeq", "inlined-identical", "inlined-defeq"}
    mismatch = [r for r in kept.values() if r[3] not in good]
    print("Retained signatures", len(kept), "including",
          sum(row[5] for row in kept.values()), "in edited modules",
          dict(collections.Counter(r[3] for r in kept.values())))
    build.require(not mismatch, f"Changed retained signatures {mismatch[:20]}")
    definitions = [r for r in kept.values() if r[2] == "definition"]
    print("Retained definition values", len(definitions),
          dict(collections.Counter(r[4] for r in definitions)))
    changed = [r for r in definitions if r[4] not in good]
    build.require(not changed, f"Review retained definition values {changed[:20]}")
    recursors = [r for r in kept.values() if r[2] == "recursor"]
    build.require({r[1] for r in recursors} == {n + ".rec" for n in parents - changes.keys()} and
                  all(recursion_status(r[1], r[3], r[4]) for r in recursors),
                  "Changed retained recursors")
    print("Checked", len(recursors), "retained recursors and classified", len(generated),
          "generated names")
    write_report(save, "retained.tsv",
                 [("module", "name", "kind", "type", "value", "module_edited", "origin")] +
                 sorted(kept.values()))
    write_report(save, "generated.tsv", [("module", "name", "kind", "parent")] + sorted(generated))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--baseline", type=Path, help="Verified PC-141 before sharing")
    mode.add_argument("--emit-names", action="store_true",
                      help="Print the optional PC141Names.lean compatibility source")
    parser.add_argument("--baseline-tensor", type=Path,
                        help="historical library checkout used by the pre-extraction baseline")
    parser.add_argument("--lean-env", type=Path, default=os.environ.get("LEAN_ENV"))
    parser.add_argument("--save", action="store_true", help="Write audit tables after checking")
    args = parser.parse_args()
    if args.emit_names:
        if args.save:
            parser.error("--save requires --baseline")
        tensor, _ = build.tensor_sources()
        application, _ = combined.sources()
        sys.stdout.write(legacy_names(build.order(application, allowed=set(tensor))))
        return
    if not args.baseline_tensor:
        parser.error("The historical comparison also requires --baseline-tensor")
    args.lake_deps = False
    previous = args.baseline.resolve()
    historical = args.baseline_tensor.resolve()
    install = installation(build, args)
    tw, tg = build.tensor_sources()
    digest = build.fingerprint(TENSOR, build.tensor_inputs(tw))
    validate(build, TENSOR, digest)
    app, clients = combined.sources()
    combined.check_earlier_graph(build, app, clients)
    names = exported(app)
    build.require(RELATED.keys().isdisjoint(names.keys() | DELEGATES.keys() | TRANSPORT.keys()),
                  "Duplicated comparison in related.tsv")
    endpoints, earlier = listed()
    before = previous / ".build/verify/lib/lean"
    after = CLIENT / ".build/verify/lib/lean"
    tlib = build.TENSOR_OUT / "lib/lean"
    # The baseline predates the twelve new tensor modules. Bind its own complete
    # library fingerprint and check old checkpoints with the original graph.
    old_sources = [historical / "TensorWightman.lean",
                   *sorted((historical / "TensorWightman").rglob("*.lean"))]
    old_tw = {".".join(f.relative_to(historical).with_suffix("").parts): f for f in old_sources}
    old_tg = build.order(old_tw)
    old_inputs = [*old_tw.values(), *sorted((historical / "examples").glob("*.lean")),
                  *(historical / name for name in build.CONFIG),
                  *(historical / "verification" / name for name in
                    ("build.py", "Replay.lean", "verify.py"))]
    old_digest = build.fingerprint(historical, old_inputs)
    for p, expected_digest in [(previous, old_digest), (CLIENT, digest)]:
        report = (p / "verification/combined-checks.txt").read_text()
        build.require("Adapter kernel replay passed" in report and
                      f"Tensor Wightman SHA-256 {expected_digest}" in report.splitlines(),
                      f"Missing compatible verification in {p}")
    old = {n: previous / p.relative_to(CLIENT) for n,p in app.items()}
    base = json.loads((HERE / "baseline.json").read_text())
    if (previous / ".git").exists():
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=previous, text=True)
        build.require(actual.strip() == base["commit"], "Wrong pre-extraction revision")
    record = previous / "verification/combined-checks.txt"
    build.require(sha256(record.read_bytes()).hexdigest() == base["report_sha256"] and
                  "PC-141 SHA-256 " + base["proof_inputs_sha256"] in record.read_text().splitlines(),
                  "Wrong proof report for the baseline")
    build.require(build.fingerprint(previous, old.values()) == base["lean_modules_sha256"],
                  "Changed source module in the baseline")
    compare_contracts(previous, old, base)
    for edition in [previous, CLIENT]:
        summary = (edition / "verification/combined-checks.txt").read_text()
        earlier_digest = sha256((edition / "verification/layer-checks.txt").read_bytes()).hexdigest()
        build.require("Earlier reports SHA-256 " + earlier_digest in summary.splitlines(),
                      f"Changed report of earlier checks in {edition}")
    for filename, count in [("combined-checks.txt", 72), ("layer-checks.txt", 944)]:
        before_reports, after_reports = [
            combined.REPORT.findall((edition / "verification" / filename).read_text())
            for edition in [previous, CLIENT]]
        build.require(len(before_reports) == count and before_reports == after_reports,
                      f"Changed axiom reports in {filename}")
    print("Matched all 72 public and 944 earlier axiom reports")
    current_report = (CLIENT / "verification/combined-checks.txt").read_text().splitlines()
    build.require("PC-141 SHA-256 " + build.fingerprint(CLIENT, combined.inputs(app)) in current_report,
                  "Changed sources since the new kernel replay")
    heat = (CLIENT / "verification/heat-checks.txt").read_bytes()
    build.require("Heat reports SHA-256 " + sha256(heat).hexdigest() in current_report,
                  "Changed heat and translation evidence")
    combined.check_contract(heat.decode(), CLIENT / "verification/Reuse.lean", 9)
    paths = (CLIENT / "verification/library-paths.tsv").read_bytes()
    build.require("Library paths SHA-256 " + sha256(paths).hexdigest() in current_report,
                  "Changed library path record")
    combined.check_links(paths.decode())
    for line in paths.decode().splitlines()[1:]:
        root, role, source, target, _ = line.split("\t")
        build.require(library(source) == target and (role == "excluded" or
                      source in BINDINGS["abbrev"] or source in DELEGATES),
                      f"Path at {root} uses an unreviewed checkpoint {source}")
    adapters = json.loads((HERE / "adapters.json").read_text())
    edited = {m for m in clients if old[m].read_bytes() != app[m].read_bytes()}
    build.require(edited == set(adapters), f"Unexpected client edits {edited}")
    for m, entry in adapters.items():
        build.require(sha256(old[m].read_bytes()).hexdigest() == entry["before"]
                      and sha256(app[m].read_bytes()).hexdigest() == entry["after"],
                      f"Unreviewed change to client {m}")
    sizes = [("module", "before", "after", "removed_lines", "exports")]
    counter = collections.Counter(mod for _, mod in names.values())
    for m in sorted(app):
        a, b = old[m].read_text(), app[m].read_text()
        if a != b:
            before_n, after_n = len(a.splitlines()), len(b.splitlines())
            sizes.append((m, before_n, after_n, before_n - after_n, counter[m]))
    print(f"Changed modules {len(sizes)-1}, net lines saved {sum(x[3] for x in sizes[1:])}")
    # Keep existing tables intact until all comparisons have succeeded.
    pending = {} if args.save else None
    write_report(pending, "changes.tsv", sizes)
    for mod in app:
        for folder in [before, after]:
            build.require((folder / (mod + ".olean.private")).exists(), f"Missing object for {mod}")
    listing = CLIENT / ".build/verify/exports.tsv"
    listing.write_text("".join(f"{k}\t{v[0]}\n" for k,v in sorted(names.items())))
    old_graph = build.order(old, allowed=set(old_tw))
    new_graph = build.order(app, allowed=set(tw))
    original = [*old_tg, *old_graph]
    current = [*tg, *new_graph]
    previous_tlib = historical / ".lake/verify/lib/lean"
    old_key = checkpoints(install, previous_tlib, old_tw, old_tg)
    new_key = checkpoints(install, tlib, tw, tg)
    checkpoints(install, before, old, old_graph, old_key)
    checkpoints(install, after, app, new_graph, new_key)

    verify_exports(install, app, new_graph, [after, tlib], listing.parent)

    def execute(lib, dependency, argv, extra=()):
        result = install.command(["--run", "audit/Audit.lean", *argv],
                                 [*extra, lib, dependency], cwd=CLIENT, capture=True)
        return result.splitlines()

    # Twenty early results are declared in an external contract. Compile
    # the identical consumer on each side, outside both proof trees.
    stage = Path("verification/layers/StageOne.lean")

    def stage_one(name, base, lib, dependency):
        out = listing.parent / "audit" / name
        out.mkdir(parents=True, exist_ok=True)
        unit = out / "StageOne.olean"
        source = base / stage
        result = install.command(["--root=" + str(source.parent), "-o", unit, source],
                                 [lib, dependency], cwd=CLIENT, capture=True)
        combined.check_contract(result, source, 20)
        return out

    stage_old = stage_one("before", previous, before, previous_tlib)
    stage_new = stage_one("after", CLIENT, after, tlib)
    print("Comparing declared types against the baseline", flush=True)
    roots = listing.with_name("client-theorems.txt")
    roots.write_text("".join(name + "\n" for name in sorted(endpoints)))
    raw = execute(after, tlib, ["compare", str(before), str(previous_tlib), str(stage_old),
                                str(listing), str(roots), *current, "StageOne"], extra=[stage_new])
    analyze_compare(raw, names, endpoints, earlier, pending)
    compare_retained(raw, old, app, names, pending)
    print("Tracing dependencies in the pre-extraction build", flush=True)
    # Forwarded proofs keep their source names in the new client. They
    # participate in the old-to-library comparison of definitions that
    # depend on their propositions. Check their signatures on both sides
    # and the direct call in the new kernel graph independently.
    overlap = listing.with_name("selected.tsv")
    overlap.write_text(listing.read_text() + "".join(
        f"{k}\t{v}\n" for k, v in sorted(DELEGATES.items())))
    raw = execute(before, previous_tlib, ["overlap", str(overlap), *original])
    # The subprocess helper removes trailing whitespace. Only the final
    # record can lose the two empty dependency columns.
    if raw and raw[-1].count("\t") in (10, 11):
        raw[-1] += "\t" * (12 - raw[-1].count("\t"))
    analyze_overlap(raw, names, endpoints, old, pending)
    if pending is not None:
        build.require(len(pending) == 8, "Incomplete set of comparison tables")
        for filename, text in sorted(pending.items()):
            (HERE / filename).write_text(text)
    print("Application comparison passed")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Inspect written declarations in the historical and pre-extraction Git sources.

This is a spelling and inventory check. It neither elaborates the source nor
asserts that different Lean releases have the same kernel expressions.
"""

from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parent
OLD = "lean-4.12.0-review-20261227"
BASE = "lean-4.35.0-baseline-20261227"
UPSTREAM = "c31b1ca50fab53fc525603f3bc2a7e5a799826f1"
HEADER = re.compile(
    r"^(?:@\[[^\]]+\]\s+)?(?:(?:private|protected|noncomputable) +)*"
    r"(lemma|theorem|def|abbrev|opaque|structure|inductive) +([\w.₀₁₂₃']+)", re.M)
CONTEXT = re.compile(r"^(?:variables?|include|omit|universes?) .*(?:\n[ \t]+.*)*", re.M)
END = re.compile(r":=|\bwhere\b|^(?:[a-z]|@\[\w+)", re.M)


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def snapshot(path, ref):
    try:
        data = subprocess.check_output(["git", "archive", "--format=zip", ref], cwd=path,
                                       stderr=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError) as err:
        raise SystemExit(f"Cannot read {ref} in {path}. See audit/README.md for the required archive.") from err
    with ZipFile(BytesIO(data)) as archive:
        return {name: archive.read(name) for name in archive.namelist() if name.endswith(".lean")}


def sources(rows, tensor_history, client_history):
    lock = json.loads((CLIENT / "verification/upstream.json").read_text())
    before_t = snapshot(tensor_history, OLD)
    before_c = snapshot(client_history, OLD)
    early = snapshot(client_history, UPSTREAM)
    after_t = snapshot(tensor_history, BASE)
    after_c = snapshot(client_history, BASE)
    for name, key in lock["original_sources_sha256"].items():
        path = "upstream/" + name
        require(sha256(early[path]).hexdigest() == key, f"Changed historical module {name}")
        before_c[path] = early[path]
    for name, key in lock["supplement_sha256"].items():
        if rows is None:
            continue
        src = (rows / name).read_bytes()
        require(sha256(src).hexdigest() == key, f"Wrong supplement {name}")
        if name == "StressRows.lean":
            before_c["probe/" + name] = src
        else:
            before_t["TensorWightman/" + name] = src
    for label, before, after in [("tensor", before_t, after_t), ("application", before_c, after_c)]:
        def scope(name):
            if label == "tensor":
                return name == "TensorWightman.lean" or name.startswith("TensorWightman/")
            return (name.startswith("upstream/") or Path(name).stem.startswith("PC141")
                    or name == "probe/StressRows.lean")
        original = {n for n in before if scope(n)}
        current = {n for n in after if scope(n)}
        added = {"TensorWightman/Evaluation.lean"} if label == "tensor" else set()
        if rows is None:
            added.update({"TensorWightman/FixedInsertion.lean", "TensorWightman/FixedOrders.lean"}
                         if label == "tensor" else {"probe/StressRows.lean"})
        require(not original & added and original | added == current, f"Module mismatch in {label}")
        for path in sorted(original):
            group = "earlier" if path.startswith("upstream/") else label
            yield group, path, before[path].decode(), after[path].decode()


def headers(code):
    """Read column-zero headers up to the first assignment or structure body."""
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    entries = defaultdict(list)
    for match in HEADER.finditer(code):
        start = match.end()
        end = END.search(code, start)
        text = code[start:end.start()] if end else code[start:]
        entries[match[2]].append((match[1], " ".join(text.split())))
    for idx, match in enumerate(CONTEXT.finditer(code)):
        entries[f"[context {idx+1}]"].append(("context", " ".join(match[0].split())))
    return entries


def reviewed_spelling(text):
    """Written changes found in these revisions, without a semantic assertion."""
    spellings = [
        ("ContDiff ℝ ⊤", "ContDiff ℝ ∞"),
        ("Memℒp", "MemLp"),
        ("FiniteDimensional.finrank", "Module.finrank"),
        ("[TopologicalAddGroup ", "[IsTopologicalAddGroup "),
        ("SchwartzMap.fourierTransformCLE ℂ", "FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)"),
        ("Disjoint on R", "fun i j => Disjoint (R i) (R j)"),
        ("hk'.neg'", "hk'.neg"),
        (": Symmetric P.Apart", "{u v : E} (huv : P.Apart u v) : P.Apart v u"),
        ("extends LawsThrough D d : Prop", ": Prop extends LawsThrough D d"),
        ("matrix R u v h", "Insertion.matrix R u v h"),
    ]
    for old, new in spellings:
        text = text.replace(old, new)
    return text


def check(group, path, prev, curr, counts):
    before, after = headers(prev), headers(curr)
    for name in sorted(before.keys() | after.keys()):
        old, new = before[name], after[name]
        require(len(new) >= len(old), f"Missing header {name} in {path}")
        for idx, (kind, text) in enumerate(new):
            if idx < len(old):
                prior, value = old[idx]
                counts[group, "context" if prior == "context" else "named"] += 1
                if prior == kind and text == value:
                    continue
                require(prior == kind or (prior, kind) == ("def", "theorem"),
                        f"Unreviewed declaration kind {name} in {path}")
                require(reviewed_spelling(value) == text, f"Unreviewed header {name} in {path}")
                category = "context" if prior == "context" else "kind" if prior != kind else "header"
            else:
                category, prior, value = "added", "-", "-"
            yield (group, path, name, str(idx + 1), category, prior, kind, value or "-", text or "-")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--client-history", type=Path, required=True,
                        help="archived application history with the review and baseline tags")
    parser.add_argument("--tensor-history", type=Path, required=True,
                        help="original library history with 4.12.0 and 4.35.0 review tags")
    parser.add_argument("--rows", type=Path, help="Original folder with the three 4.12.0 supplement sources")
    parser.add_argument("--save", action="store_true", help="Regenerate the complete comparison table")
    args = parser.parse_args()
    if args.save and args.rows is None:
        parser.error("The full table includes the historical supplement. Supply --rows.")
    totals, modules = Counter(), Counter()
    changes = []
    for group, path, old, current in sources(args.rows, args.tensor_history.resolve(),
                                             args.client_history.resolve()):
        modules[group] += 1
        changes.extend(check(group, path, old, current, totals))
    expect = 896 if args.rows else 893
    require(sum(modules.values()) == expect, "Incomplete comparison")
    table = HERE / "port.tsv"
    header = "group\tfile\tname\toccurrence\tchange\told_kind\tnew_kind\tbefore\tafter\n"
    text = header + "".join("\t".join(fields) + "\n" for fields in changes)
    if args.save:
        table.write_text(text)
    else:
        stored = table.read_text().splitlines(keepends=True)
        if args.rows is None:
            paths = {"probe/StressRows.lean", "TensorWightman/FixedInsertion.lean", "TensorWightman/FixedOrders.lean"}
            stored = [row for row in stored if row.split("\t")[1] not in paths]
        require(text == "".join(stored), "Different historical header comparison")
    for key in sorted(modules):
        print(key, modules[key], "modules,", totals[key, "named"], "named headers,",
              totals[key, "context"], "section context commands")
    print("Differences", dict(Counter(row[4] for row in changes)))
    print("No missing header occurrences in", expect, "paired source modules")
    if args.rows is None:
        print("Historical supplement omitted. Supply --rows to include three more modules.")


if __name__ == "__main__":
    main()

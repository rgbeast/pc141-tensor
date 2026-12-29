#!/usr/bin/env python3
"""Check citations and resolve the article's Lean links in an offline checkout."""

from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import json
import re
import sys
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
OUTPUT = ROOT / ".work/paper"
LIB = ROOT / ".lake/packages/tensorWightman"
DECL = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|protected|private|public|partial)\s+)*"
    r"(?:lemma|theorem|def|abbrev|structure|inductive|class)\s+([^\s:({\[]+)", re.M
)
REF = re.compile(r"\\(lean|tw)\{([\w./-]+)\}\{([\w.']+)\}")


def source_files():
    files = defaultdict(list)
    for directory in ["", "free", "probe", "examples", "observations", "limits", "upstream"]:
        paths = ROOT.glob("*.lean") if not directory else (ROOT / directory).rglob("*.lean")
        for path in paths:
            files[path.stem].append(path)
    return files


def source_line(path, name):
    text = path.read_text(encoding="utf-8")
    matches = [m for m in DECL.finditer(text) if m[1] == name]
    if len(matches) != 1:
        raise ValueError(f"{path.name} has {len(matches)} declarations named {name}")
    return 1 + text[:matches[0].start(1)].count("\n")


def write(path, body):
    path.write_text("\n".join(body) + "\n", encoding="utf-8")


def check_record():
    """Confirm that the published numbers and input digests refer to this source tree."""
    sys.path.insert(0, str(ROOT / "verification"))
    import combined

    core = combined.package.load_driver()
    modules, _ = core.tensor_sources()
    lib = core.fingerprint(LIB, core.tensor_inputs(modules))
    rev = combined.package.validate(core, LIB, lib)
    app = core.fingerprint(ROOT, combined.inputs(combined.sources()[0]))
    report = (ROOT / "verification/combined-checks.txt").read_bytes()
    if sha256(report).hexdigest() not in (PAPER / "verification.tex").read_text():
        raise SystemExit("The manuscript cites a different joint verification record")
    record = report.decode("utf-8").splitlines()
    expected = {
        f"Tensor Wightman commit {rev}", f"Tensor Wightman SHA-256 {lib}",
        f"PC-141 SHA-256 {app}", "Project modules including the root 920",
        "Modules in dependency order, 299 tensor, 587 earlier, 23 client, 11 observations",
        "Verified 163 named theorems and checked dependency paths",
        "Definitional equalities 73", "Observation proof paths 12",
        "Observation axiom reports 119", "Public axiom reports 72",
        "Heat and translation axiom reports 9", "Adapter kernel replay passed",
        "Axioms in the full closure [propext, Classical.choice, Quot.sound]",
    }
    for label, filename in [("Heat reports", "heat-checks.txt"),
                            ("Library paths", "library-paths.tsv"),
                            ("Earlier reports", "layer-checks.txt"),
                            ("Observation reports", "observation-checks.txt")]:
        digest = sha256((ROOT / "verification" / filename).read_bytes()).hexdigest()
        expected.add(f"{label} SHA-256 {digest}")
    missing = expected.difference(record)
    if missing:
        raise SystemExit(f"Update the proof report or review the manuscript for {sorted(missing)}")
    safe, theorems = next(re.fullmatch(
        r"Safe declarations (\d+), theorem declarations (\d+)", line
    ).groups() for line in record if line.startswith("Safe declarations "))
    skipped = next(re.fullmatch(
        r"Excluded unsafe or partial declarations (\d+), none used by safe declarations", line
    )[1] for line in record if line.startswith("Excluded unsafe or partial declarations "))
    parts = [int(line.split()[1]) for line in record if line.startswith("Replayed ")]
    if sum(parts) != int(safe) or int(theorems) > int(safe):
        raise SystemExit("Inconsistent kernel replay counts")
    write(OUTPUT / "proof-report.tex", [
        r"\newcommand{\numberSafe}{" + f"{int(safe):,}" + "}",
        r"\newcommand{\numberTheorems}{" + f"{int(theorems):,}" + "}",
        r"\newcommand{\numberExcluded}{" + skipped + "}",
        r"\newcommand{\tensorDigest}{\src{" + lib + "}}",
        r"\newcommand{\applicationDigest}{\src{" + app + "}}",
    ])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write-map", action="store_true", help="refresh the repository source map")
    args = parser.parse_args()
    OUTPUT.mkdir(parents=True, exist_ok=True)
    check_record()
    text = "\n".join(f.read_text(encoding="utf-8") for f in sorted(PAPER.glob("*.tex")))
    keys = re.findall(r"\\bibitem\{([^{}]+)\}", text)
    refs = {k for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^{}]+)\}", text)
            for k in group.split(",")}
    if set(keys) != refs or len(keys) != len(set(keys)):
        raise ValueError(f"Uncited {set(keys)-refs}, unresolved {refs-set(keys)} or duplicate keys")
    links = set(REF.findall(text))
    if text.count(r"\lean{") + text.count(r"\tw{") != len(REF.findall(text)):
        raise ValueError("Malformed declaration reference")
    files = source_files()
    package = next(p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
                   if p["name"] == "tensorWightman")
    rev = package["rev"]
    if not re.fullmatch("[0-9a-f]{40}", rev) or rev not in text:
        raise ValueError("The paper must identify the full TensorWightman revision")
    public = package["url"].removesuffix(".git") + "/blob/" + rev + "/"
    groups, destinations, rows, errors = defaultdict(list), [], [], []
    for i, (kind, module, name) in enumerate(sorted(links), 1):
        try:
            if kind == "tw":
                path = LIB / "TensorWightman" / (module + ".lean")
            else:
                paths = files[module] if "/" not in module else [ROOT / (module + ".lean")]
                if len(paths) != 1:
                    raise ValueError(f"Expected one application module for {module}, found {paths}")
                path = paths[0]
            line = source_line(path, name)
        except (ValueError, OSError) as error:
            errors.append(str(error))
            continue
        if kind == "tw":
            filename = path.relative_to(LIB).as_posix()
            url = f"{public}{filename}#L{line}"
            value = url.replace("#", r"\#")
            key = f"tw:{module}:{name}"
        else:
            filename = path.relative_to(ROOT).as_posix()
            url = f"../{filename}#L{line}"
            value = str(i)
            key = f"dest:{module}:{name}"
            groups[filename].append((line, name, value))
        rows.append((kind, filename, line, name, url))
        destinations.append(r"\expandafter\def\csname " + key + r"\endcsname{" + value + "}")
    if errors:
        raise SystemExit("\n".join(errors))
    index = []
    for filename, entries in sorted(groups.items()):
        items = [r"\entry{" + value + "}{" + name + "}{" + str(line) + "}"
                 for line, name, value in sorted(entries)]
        index.append(r"\codefile{" + filename + "}{" + r",\space ".join(items) + "}")
    mapping = ["# Paper 2 · Lean source map", "",
               "Each identifier links to its declaration. The PDF uses the same line numbers for "
               "the application and direct links for the pinned library.", ""]
    for kind, heading in [("lean", "Application"), ("tw", "TensorWightman")]:
        mapping += ["## " + heading, "", "| Source | Line | Declaration |", "|---|---:|---|"]
        for k, filename, line, name, url in sorted(rows):
            if k == kind:
                mapping.append(f"| `{filename}` | {line} | [`{name}`]({url}) |")
        mapping.append("")
    write(OUTPUT / "destinations.tex", destinations)
    write(OUTPUT / "source-index.tex", index)
    write(OUTPUT / "lean-map.md", mapping[:-1])
    path = PAPER / "lean-map.md"
    data = (OUTPUT / "lean-map.md").read_bytes()
    if args.write_map:
        path.write_bytes(data)
    elif not path.exists() or path.read_bytes() != data:
        raise SystemExit("Stale source map. Run python3 -B paper/links.py --write-map.")


if __name__ == "__main__":
    main()

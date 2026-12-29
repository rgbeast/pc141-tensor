#!/usr/bin/env python3
"""Cross-check the published migration tables against one another and the current sources.

This offline inventory check needs no Lean objects or archived development trees.
Only compare.py reads the historical kernel expressions.
"""

from collections import Counter
import csv
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "verification"))
import combined


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def rows(table):
    with (HERE / f"{table}.tsv").open(encoding="utf-8", newline="") as src:
        for row in csv.DictReader(src, delimiter="\t", quoting=csv.QUOTE_NONE):
            require(None not in row and None not in row.values(), f"Malformed row in {table}.tsv")
            yield row


def index(table, key):
    entries = {}
    for row in rows(table):
        name = row[key]
        require(name not in entries, f"Duplicate {name} in {table}.tsv")
        entries[name] = row
    return entries


def main():
    modules, _ = combined.sources()
    changes = index("changes", "module")
    removed = 0
    for name, row in changes.items():
        require(name in modules, f"Missing module {name}")
        after = len(modules[name].read_text(encoding="utf-8").splitlines())
        delta = int(row["before"]) - after
        require(after == int(row["after"]) and delta == int(row["removed_lines"]),
                f"Changed line totals for {name}")
        removed += delta
    require((len(changes), removed) == (299, 14479), "Changed extraction totals")

    shared = index("reach", "source")
    retained = index("retained", "name")
    generated = index("generated", "name")
    names = shared.keys() | retained.keys() | generated.keys()
    require((len(shared), len(retained), len(generated), len(names)) == (2183, 6340, 2360, 10883),
            "The three groups must partition the 10,883 original names")
    for name, row in generated.items():
        require(row["parent"] in names, f"Missing parent for {name}")

    accepted = {"identical", "defeq", "inlined-defeq"}
    values = 0
    for name, row in retained.items():
        require(row["type"] in accepted, f"Missing type comparison for {name}")
        require(row["module"] in modules and row["module_edited"] == str(int(row["module"] in changes)),
                f"Inconsistent source module for {name}")
        if row["kind"] == "definition":
            require(row["value"] in accepted, f"Missing value comparison for {name}")
            values += 1
    require(values == 1636, "Changed number of retained definition values")

    pairs = {(name, row["library"]) for name, row in shared.items()}
    types = [(r["before"], r["after"]) for r in rows("types") if r["group"] == "shared"]
    candidates = [(r["name"], r["candidate"]) for r in rows("overlap") if r["decision"] == "shared"]
    require(len(types) == len(candidates) == len(pairs) and set(types) == set(candidates) == pairs,
            "The recorded library replacements disagree")
    direct = {r["target"] for r in rows("users")}
    fields = ["from_distributions", "any_client_endpoint", "direct"]
    for name, row in shared.items():
        require(all(row[f] in {"0", "1"} for f in fields), f"Invalid use flag for {name}")
        require(row["from_distributions"] == "0" or row["any_client_endpoint"] == "1",
                f"Missing path to {name}")
        require((row["direct"] == "1") == (row["library"] in direct), f"Wrong use flag for {name}")
    totals = [sum(int(row[f]) for row in shared.values()) for f in fields]
    require(totals == [1943, 2111, 1079], "Changed reach totals")

    edits = Counter(r["change"] for r in rows("port"))
    require(edits == {"header": 158, "kind": 10, "context": 19, "added": 5},
            "Changed port inventory")
    print(f"Checked {len(modules)} modules and {len(changes)} edited line counts, net saving {removed}")
    print(f"Original names {len(names)}, shared {len(shared)}, retained {len(retained)}, generated {len(generated)}")
    print(f"Recorded comparisons for {values} definition values, library use totals {totals}")
    print("Table consistency passed. No kernel replay or historical builds were run.")


if __name__ == "__main__":
    main()

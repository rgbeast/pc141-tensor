#!/usr/bin/env python3
"""Exercise both comparison modes on tiny positive and negative controls, using Lean alone."""

import argparse
import os
from pathlib import Path
import subprocess
from shutil import which
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
START = """module

@[expose] public section
namespace TensorWightman.Checks
structure Valid where
  field : Nat
structure Mismatch where
  field : Nat
  extra : Nat
def shared : Nat := 7
def bad : Nat := 8
theorem selected : (⟨1, by decide⟩ : Fin 3).val = 1 := rfl
end TensorWightman.Checks

namespace SpinGap.Checks
structure LocalStable where
  value : Nat
"""
BEFORE = START + """def shared : Nat := 7
def bad : Nat := 9
structure Valid where
  field : Nat
structure Mismatch where
  field : Nat
structure PairFields where
  a : Nat
  b : Nat
inductive LocalOrder where
  | one
  | two
def keepAlias : Nat := shared
private theorem helper._abel_1 : 1 < 3 := by decide
theorem helper._proof_1 : 1 < 3 := helper._abel_1
theorem selected : (⟨1, helper._proof_1⟩ : Fin 3).val = 1 := rfl
def keep : Fin 3 := ⟨1, helper._proof_1⟩
def changeData : Fin 3 := ⟨1, helper._proof_1⟩
theorem changeType : 1 < 3 := helper._proof_1
theorem stableType : 4 < 5 := by decide
end SpinGap.Checks
"""
AFTER = START + """structure PairFields where
  b : Nat
  a : Nat
inductive LocalOrder where
  | two
  | one
def keepAlias : Nat := TensorWightman.Checks.shared
def increment : Nat := TensorWightman.Checks.shared + 1
theorem onlyType : TensorWightman.Checks.shared = 7 := Eq.refl 7
def keep : Fin 3 := ⟨1, by decide⟩
def changeData : Fin 3 := ⟨2, by decide⟩
theorem changeType : 2 < 3 := by decide
theorem stableType : 4 < 5 := by decide
end SpinGap.Checks
"""

LINKS = """module

@[expose] public section
namespace TensorWightman.QFT.Probe
def actual (i : Nat) := i + 1
def other (i : Nat) := i + 1
def switched (a b : Nat) := a + b
theorem proof (i : Nat) : i = i := rfl
theorem separate (i : Nat) : i = i := rfl
end TensorWightman.QFT.Probe

namespace SpinGap.Pilot.Probe
abbrev actual (i : Nat) := TensorWightman.QFT.Probe.actual i
abbrev other (i : Nat) := TensorWightman.QFT.Probe.other i + 0
abbrev switched (a b : Nat) := TensorWightman.QFT.Probe.switched b a
theorem proof (i : Nat) : i = i := TensorWightman.QFT.Probe.proof i
theorem separate (i : Nat) : i = i := by
  exact Eq.trans (TensorWightman.QFT.Probe.separate i) rfl
def localOnly : Nat := 0
end SpinGap.Pilot.Probe
"""

PATH_TEST = """import Forwarding
open Lean PC141Audit

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let f ← findOLean `Links
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
    OLeanLevel.private.adjustFileName f]
  let some (data, _) := parts[2]? | throw <| IO.userError "Missing test objects"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    fresh := fresh.insert ci.name ci
  for k in ["actual", "proof", "localOnly"] do
    let n := Name.str `SpinGap.Pilot.Probe k
    let expected := if k == "localOnly" then n else Name.str `TensorWightman.QFT.Probe k
    unless (← implementation fresh n) == expected do
      throw <| IO.userError s!"Wrong checkpoint for {n}"
  for k in ["other", "switched", "separate", "absent"] do
    let n := Name.str `SpinGap.Pilot.Probe k
    unless k == "absent" || fresh.contains n do throw <| IO.userError s!"Missing {n}"
    let accepted ← try
      let _ ← implementation fresh n
      pure true
    catch _ => pure false
    if accepted then throw <| IO.userError s!"Invalid alias accepted at {n}"
  IO.println "Forwarding controls passed"
"""


def controls(directory, lean):
    def run(folder, *args):
        env = dict(os.environ, TMPDIR=str(directory), TEMP=str(directory), TMP=str(directory),
                   LEAN_PATH=str(folder), LEAN_NUM_THREADS="1")
        result = subprocess.run([lean, "-j1", *args], cwd=folder, env=env, text=True,
                                stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout or f"Lean exited with status {result.returncode}")
        return result.stdout

    before, after = directory / "before", directory / "after"
    for folder, source in [(before, BEFORE), (after, AFTER)]:
        folder.mkdir()
        (folder / "Probe.lean").write_text(source)
        run(folder, "-o", "Probe.olean", "Probe.lean")
    mapping = directory / "names.tsv"
    mapping.write_text("SpinGap.Checks.selected\tTensorWightman.Checks.selected\n"
                       "SpinGap.Checks.shared\tTensorWightman.Checks.shared\n"
                       "SpinGap.Checks.bad\tTensorWightman.Checks.bad\n"
                       "SpinGap.Checks.Valid\tTensorWightman.Checks.Valid\n"
                       "SpinGap.Checks.Valid.mk\tTensorWightman.Checks.Valid.mk\n"
                       "SpinGap.Checks.Mismatch\tTensorWightman.Checks.Mismatch\n"
                       "SpinGap.Checks.Mismatch.mk\tTensorWightman.Checks.Mismatch.mk\n")
    roots = directory / "roots.txt"
    roots.write_text("SpinGap.Checks.keepAlias\n")

    def check(expected, actual):
        for name, value in expected.items():
            if actual.get(name) != value:
                raise SystemExit(f"Expected {name} {value}, observed {actual.get(name)}")

    audit = HERE / "Audit.lean"
    raw = run(after, "--run", audit, "compare", before, before, before, mapping, roots, "Probe")
    observed = {}
    for line in raw.splitlines():
        mod, old, new, kind, status, value = line.split("\t")
        if mod == "Probe" and old.startswith("SpinGap.Checks."):
            observed[old.removeprefix("SpinGap.Checks.")] = (status, value)
        elif mod == "user" and kind == "TensorWightman.Checks.shared":
            observed["use." + new.split(".")[-1]] = status
        elif mod == "reach":
            observed["reach." + old.split(".")[-1]] = (kind, value)
    check({"use.keepAlias": "forward", "use.increment": "body", "use.onlyType": "direct",
           "stableType": ("identical", "-"), "changeType": ("different", "-"),
           "keep": ("identical", "inlined-defeq"), "changeData": ("identical", "inlined-different"),
           "selected": ("expanded-defeq", "-"),
           "LocalStable.value": ("identical", "identical"),
           "LocalStable.rec": ("identical", "identical"),
           "LocalOrder": ("family", "-"), "LocalOrder.one": ("family", "-"),
           "PairFields.a": ("identical", "different"), "PairFields.b": ("identical", "different"),
           "Valid": ("identical", "-"), "Valid.mk": ("identical", "-"),
           "Valid.rec": ("identical", "identical"), "Mismatch.mk": ("family", "-"),
           "keepAlias": ("identical", "identical"), "reach.shared": ("removed", "true"),
           "reach.bad": ("removed", "false")}, observed)

    if observed["LocalOrder.rec"][1] != "constructor":
        raise SystemExit(f"Missed a constructor reorder in a retained type {observed['LocalOrder.rec']}")
    if observed["Mismatch.rec"][1] != "constructor":
        raise SystemExit(f"Missed a change in recursor field count: {observed['Mismatch.rec']}")

    # A changed definition can have the same type. Test the second comparison
    # because the first compares only signatures at a replacement target.
    raw = run(before, "--run", audit, "overlap", mapping, "Probe")
    selected = {}
    for line in raw.splitlines():
        fields = line.split("\t")
        if fields[1].startswith("SpinGap.Checks."):
            selected[fields[1].split(".")[-1]] = tuple(fields[9:11])
    check({"shared": ("identical", "identical"), "bad": ("identical", "different")}, selected)
    print("Comparison controls passed for types, values, proof helpers, recursors and reachability")

    # Test the exact resolver used by the replay. Logical equivalence,
    # mentioning a target and permuting arguments are all insufficient.
    (after / "Links.lean").write_text(LINKS)
    (after / "PathTest.lean").write_text(PATH_TEST)
    forwarding = HERE.parent / "verification/Forwarding.lean"
    run(after, "--root=" + str(forwarding.parent), "-o", "Forwarding.olean", forwarding)
    run(after, "-o", "Links.olean", "Links.lean")
    report = run(after, "--run", "PathTest.lean")
    if "Forwarding controls passed" not in report.splitlines():
        raise SystemExit(report)
    print("Forwarding controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="Lean executable (default: lean on PATH)")
    args = parser.parse_args()
    if args.lean is None:
        if not which("lean"):
            parser.error("Place the pinned Lean on PATH or supply --lean")
        args.lean = Path(which("lean"))
    work = HERE.parent / ".build"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work, prefix="comparison-") as scratch:
        controls(Path(scratch), args.lean.absolute())

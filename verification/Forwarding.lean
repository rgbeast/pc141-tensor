import Lean

/-! Detect exact aliases in the complete, replayed project graph. -/

open Lean
namespace PC141Audit

/-- Corresponding name in the pinned library. This function never modifies the
graph. Names without a library implementation keep their original meaning. -/
def libraryName? (fresh : Std.HashMap Name ConstantInfo) (d : Name) : Option Name := do
  guard (d.getRoot == `SpinGap)
  let name := if (`SpinGap.Pilot).isPrefixOf d then
      d.replacePrefix `SpinGap.Pilot `TensorWightman.QFT
    else d.replacePrefix `SpinGap `TensorWightman
  guard (fresh.contains name)
  return name

/-- Resolve a historical checkpoint only if the local constant is the exact
library constant applied to its own arguments in order. Neither a proof of the
same proposition nor a term which merely mentions the library name suffices.
The kernel has already accepted both declarations. -/
def implementation (fresh : Std.HashMap Name ConstantInfo) (d : Name) : IO Name := do
  let some localInfo := fresh[d]? | throw <| IO.userError s!"Unknown checkpoint {d}"
  let some name := libraryName? fresh d | return d
  let libraryInfo := fresh[name]!
  let sameKind := match localInfo, libraryInfo with
    | .thmInfo _, .thmInfo _ | .defnInfo _, .defnInfo _ => true
    | _, _ => false
  let value := (localInfo.value? true).bind Expr.etaExpanded?
  let expected := Expr.const name (localInfo.levelParams.map Level.param)
  unless sameKind && localInfo.levelParams == libraryInfo.levelParams && value == some expected do
    throw <| IO.userError s!"Checkpoint {d} is not a direct application of {name}"
  return name

end PC141Audit

import Lean

/-! Read complete module data for a conservative comparison across the two
namespaces. These diagnostics never create or modify kernel declarations. -/

open Lean

def importedData (m : Name) : IO ModuleData := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
    OLeanLevel.private.adjustFileName f]
  let some (d, _) := parts[2]? | throw <| IO.userError s!"Missing complete object {m}"
  return d

def renameRoot (n : Name) : Name :=
  if n.getRoot != `SpinGap then n
  else if `SpinGap.Pilot |>.isPrefixOf n then n.replacePrefix `SpinGap.Pilot `TensorWightman.QFT
  else n.replacePrefix `SpinGap `TensorWightman

/-- Rename project constants and the structure names in projections. Since
`Expr.replace` skips children after a hit, repeat for nested projections.
A residual source name can only make this diagnostic more conservative. -/
def renameExpr (ren : Name → Name) (e : Expr) : Expr := Id.run do
  let mut a := e
  for _ in [:e.approxDepth.toNat + 1] do
    let b := a.replace fun
      | .const n us => if ren n == n then none else some (.const (ren n) us)
      | .proj n i x => if ren n == n then none else some (.proj (ren n) i x)
      | _ => none
    if b == a then return b
    a := b
  return a

def normalizeProject := renameExpr renameRoot

/-- A failure to normalize a reference says nothing about mathematical equivalence.
Check the relabelled expression before asking the kernel for definitional equality. -/
def compareChecked (env : Environment) (a target : Expr) : String :=
  if a == target then "identical"
  else if !a.getUsedConstantsAsSet.toList.all (fun d => env.contains d) then "missing"
  else if let .ok _ := Kernel.check env {} a then
    if Kernel.isDefEqGuarded env {} a target then "defeq" else "different"
  else "ill-typed"

def compareExpr (env : Environment) (raw target : Expr) : String :=
  compareChecked env (normalizeProject raw) target

def readChanges (path : System.FilePath) : IO (Std.HashMap Name Name) := do
  let mut changes : Std.HashMap Name Name := {}
  for row in (← IO.FS.lines path) do
    let [before, after] := row.splitOn "\t" | throw <| IO.userError "Bad renaming"
    let a := before.toName
    let b := after.toName
    unless a.getRoot == `SpinGap && renameRoot a == b && !changes.contains a do
      throw <| IO.userError s!"Unexpected or duplicate change {a} {b}"
    changes := changes.insert a b
  return changes

/-- Six recursive definitions use generated matching and recursion code.
Compare these constants separately, outside the count of shared declarations.
Check all shared recursors, including the indexed one. -/
def includeRecursion (changes : Std.HashMap Name Name) : Std.HashMap Name Name := Id.run do
  let mut result := changes
  -- A constructor called mk identifies all the ordinary shared records.
  -- The indexed Cuts below have two differently named constructors.
  for (n, _) in changes do
    if let .str parent "mk" := n then
      if changes.contains parent then
        let recName := parent.str "rec"
        result := result.insert recName (renameRoot recName)
  for parent in [`SpinGap.Pilot.Lists.Cut.atLength, `SpinGap.Pilot.Lists.Cut.join,
      `SpinGap.Pilot.Lists.Cut.pieces, `SpinGap.Pilot.Lists.Cut.fuse,
      `SpinGap.Pilot.Reconstruction.Original.product, `SpinGap.Pilot.Wightman.System.wordMap] do
    if changes.contains parent then
      for key in ["_f", "match_1"] do
        let n := Name.str parent key
        result := result.insert n (renameRoot n)
  if changes.contains `SpinGap.Pilot.Lists.Cut then
    for n in [`SpinGap.Pilot.Lists.Cut.rec, `SpinGap.Pilot.Lists.Cut.casesOn,
        `SpinGap.Pilot.Lists.Cut.below, `SpinGap.Pilot.Lists.Cut.brecOn,
        `SpinGap.Pilot.Lists.Cut.brecOn.go] do
      result := result.insert n (renameRoot n)
  return result

/-- Compare structural data that the type expression alone does not record. -/
def sameFamily (ren : Name → Name) (source dest : ConstantInfo) : Bool :=
  match source, dest with
  | .inductInfo a, .inductInfo b =>
    a.all.map ren == b.all && a.ctors.map ren == b.ctors && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    ren a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
    a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | _, _ => true

/-- Check the complete list of reduction rules, including the field counts
and right-hand sides. Match the constructors in order. -/
def compareRecursor (ren : Name → Name) (checkRule : Expr → Expr → String)
    (a b : RecursorVal) : String := Id.run do
  unless a.all.map ren == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
      a.isUnsafe == b.isUnsafe && a.rules.length == b.rules.length do return "shape"
  let mut inlined := false
  let mut reduced := false
  for x in a.rules, y in b.rules do
    unless ren x.ctor == y.ctor && x.nfields == y.nfields do return "constructor"
    let rhs := checkRule x.rhs y.rhs
    unless ["identical", "defeq", "inlined-identical", "inlined-defeq"].contains rhs do
      return "rule-" ++ rhs
    inlined := inlined || rhs.startsWith "inlined-"
    reduced := reduced || rhs.endsWith "defeq"
  return (if inlined then "inlined-" else "") ++ (if reduced then "defeq" else "identical")

def kind (ci : ConstantInfo) : String :=
  match ci with
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

def generatedProof (n : Name) : Bool :=
  match n with
  -- The norm proof for Shell.turn also uses this generated equation
  -- from the original order of coordinates. Expand its own checked proof.
  | .str _ s => s.startsWith "_proof_" || (n.getRoot == `_private && s.startsWith "_abel_") ||
      n == `SpinGap.Pilot.Wightman.ordered.eq_1
  | _ => false

/-- An auxiliary proof can move when an earlier definition is replaced by
an import. Only expand theorem constants with a recognized generated name.
Include private abelian group proofs nested inside a helper. The size of
the source environment bounds the depth of this acyclic dependency graph. -/
def expandHelpers (lookup : Name → Option ConstantInfo) (bound : Nat) (raw : Expr) : Expr := Id.run do
  let mut value := raw
  for _ in [:bound] do
    let next := value.replace fun
      | .const n us => do
        if !generatedProof n then none else
          let ci ← lookup n
          if ci.isTheorem then some (ci.instantiateValueLevelParams! us true) else none
      | _ => none
    if next == value then break
    value := next
  return value

/-- Submit the original expression with its proof helpers expanded to the kernel
in the new environment. This procedure never supplies a new proof. -/
def compareRetained (env : Environment) (relabel : Expr → Expr)
    (prior : Std.HashMap Name ConstantInfo) (raw goal : Expr) : String := Id.run do
  let direct := compareChecked env (relabel raw) goal
  if direct == "identical" || direct == "defeq" then return direct
  if !raw.getUsedConstantsAsSet.toList.any generatedProof then return direct
  let value := expandHelpers (fun n => prior[n]?) prior.size raw
  if value == raw then return direct
  return "inlined-" ++ compareChecked env (relabel value) goal

def isHelper (changes : Std.HashMap Name Name) (n : Name) : Bool :=
  match n with
  | .str parent s => changes.contains parent && s.startsWith "_proof_"
  | _ => false

/-- Handle two sources of dependent references. The local word kernel has a
one-line definition in terms of the vacuum functional. Expand that definition
before relabelling. Map a generated proof of a selected declaration only after
checking that the two proof types agree. No replacement of proof constants in
the actual checked modules is involved. -/
def compareSelected (env : Environment) (changes : Std.HashMap Name Name)
    (lookup : Name → Option ConstantInfo) (bound : Nat) (raw goal : Expr) : String := Id.run do
  let relabel := renameExpr (fun n => changes.getD n n)
  let direct := compareChecked env (relabel raw) goal
  if direct == "identical" || direct == "defeq" then return direct
  let expanded := raw.replace fun
    | .const n us =>
      if n == `SpinGap.Pilot.Reconstruction.Functionals.kernel then do
        let ci ← lookup n
        if ci matches .defnInfo _ then some (ci.instantiateValueLevelParams! us) else none
      else none
    | _ => none
  let mut ren := changes
  let candidates := expanded.getUsedConstantsAsSet.toList.filter (isHelper changes)
  for _ in [:candidates.length] do
    let mut moved := false
    for n in candidates do
      if ren.contains n then continue
      let some a := lookup n | continue
      let some b := env.find? (renameRoot n) | continue
      if !a.isTheorem || !b.isTheorem || a.levelParams != b.levelParams then continue
      let u := renameExpr (fun k => ren.getD k k) a.type
      let status := compareChecked env u b.type
      if status == "identical" || status == "defeq" then
        ren := ren.insert n b.name
        moved := true
    if !moved then break
  let revised := renameExpr (fun n => ren.getD n n) expanded
  let test := compareChecked env revised goal
  if test == "identical" || test == "defeq" then return "expanded-" ++ test
  -- Some source helpers have no identically named target. Expand their
  -- original proofs before applying the selected names and rechecking.
  let inlined := expandHelpers lookup bound expanded
  if inlined != expanded then
    let finalTest := compareChecked env (relabel inlined) goal
    if finalTest == "identical" || finalTest == "defeq" then return "expanded-" ++ finalTest
  return direct

def auditOverlap (path : System.FilePath) (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {} 0 (level := .private)
  let changes := includeRecursion (← readChanges path)
  let exactNames := renameExpr (fun n => changes.getD n n)
  let mut data : Std.HashMap Name (Name × ConstantInfo) := {}
  for mod in args do
    let m := mod.toName
    for c in (← importedData m).constants do
      if let some (_, prior) := data[c.name]? then
        unless prior == c || prior.isUnsafe || prior.isPartial do
          throw <| IO.userError s!"Different repeated constants {c.name} in module {m}"
      unless c.isUnsafe || c.isPartial || data.contains c.name do
        data := data.insert c.name (m,c)
  for (n,(m,ci)) in data.toList do
    let mut uses := #[]
    for u in ci.getUsedConstantsAsSet do
      if data.contains u then uses := uses.push u.toString
    let active := !n.isInternalOrNum && !n.isImplementationDetail
    let mut typeUses := #[]
    let mut matchFields := ["-","-","-","-","-"]
    let mut selected := ["-", "-"]
    if n.getRoot == `SpinGap then
      let target := renameRoot n
      if let some (t,other) := data[target]? then
        let sameType := if ci.levelParams != other.levelParams then "levels"
          else compareExpr env ci.type other.type
        let sameBody := match ci.value? true, other.value? true with
          | some e, some f =>
              if ci.isTheorem then
                if normalizeProject e == f then "same-proof" else "other-proof"
              else if active && (sameType == "identical" || sameType == "defeq") then
                compareExpr env e f
              else "unchecked"
          | _, _ => "-"
        matchFields := [t.toString,target.toString,kind other,sameType,sameBody]
        if active || changes.contains n then
          for u in ci.type.getUsedConstantsAsSet do
            if data.contains u then typeUses := typeUses.push u.toString
          let expand := changes.contains n
          let evaluatePair : Expr → Expr → String :=
            if expand then compareSelected env changes (fun k => env.find? k) data.size
            else fun a b => compareChecked env (exactNames a) b
          let selectedType := if ci.levelParams != other.levelParams then "levels"
            else evaluatePair ci.type other.type
          let selectedBody := match ci, other with
            | .defnInfo a, .defnInfo b =>
                if ["identical", "defeq", "expanded-identical", "expanded-defeq"].contains selectedType then
                  evaluatePair a.value b.value
                else "unchecked"
            | _, _ => "-"
          selected := [selectedType, selectedBody]
    IO.println (String.intercalate "\t" ([m.toString,n.toString,kind ci,toString active] ++
      matchFields ++ selected ++ [String.intercalate "|" typeUses.toList,
        String.intercalate "|" uses.toList]))

def closure (edges : Std.HashMap Name (Array Name)) (roots : Array Name) :
    Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    let some deps := edges[n]? | continue
    seen := seen.insert n
    for d in deps do
      unless seen.contains d do todo := todo.push d
  return seen

/-- Compare retained declarations with the verified pre-extraction baseline.
The old objects are read as data only. Only listed renamings can rewrite constants. -/
def compareBaseline (folder tensorFolder stageFolder aliases clients : System.FilePath) (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {} 0 (level := .private)
  let names ← readChanges aliases
  let mapping := includeRecursion names
  let ren := fun (n : Name) => mapping.getD n n
  let relabel := renameExpr ren
  let mut prior : Std.HashMap Name ConstantInfo := {}
  let mut edges : Std.HashMap Name (Array Name) := {}
  for mod in args do
    let tensor := mod.toName.getRoot == `TensorWightman
    let externalTest := mod == "StageOne"
    for c in (← importedData mod.toName).constants do
      if c.isUnsafe || c.isPartial then continue
      let deps := c.getUsedConstantsAsSet
      edges := edges.insert c.name deps.toList.toArray
      if tensor || externalTest then continue
      let value := c.value? true
      let head := value.bind Expr.etaExpanded?
      let uses := value.map Expr.getUsedConstantsAsSet
      for d in deps do
        if d.getRoot == `TensorWightman then
          let exactCall := head == some (.const d (c.levelParams.map Level.param))
          let mode := if exactCall then "forward"
            else if uses.any (fun refs => refs.contains d) then "body" else "direct"
          IO.println (String.intercalate "\t" ["user",mod,c.name.toString,d.toString,mode,"-"])
    if tensor && !["TensorWightman.FiniteConvergence", "TensorWightman.GramCompactness",
        "TensorWightman.GramLimits"].contains mod then continue
    let root := if tensor then tensorFolder else if externalTest then stageFolder else folder
    let file := root / (mod.replace "." "/" ++ ".olean")
    let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
      OLeanLevel.private.adjustFileName file]
    let some (d, _) := parts[2]? | throw <| IO.userError s!"Missing baseline object {mod}"
    for ci in d.constants do
      if (generatedProof ci.name && ci.isTheorem) || ci.name == `SpinGap.Pilot.Reconstruction.Functionals.kernel then
        prior := prior.insert ci.name ci
    for ci in d.constants do
      let n := ci.name
      if ci.isUnsafe || ci.isPartial then continue
      let auxiliary := mapping.contains n && !names.contains n
      if !auxiliary && (n.isInternalOrNum || n.isImplementationDetail) then continue
      let target := ren n
      let mut verdict := "absent"
      let mut body := "-"
      if let some other := env.find? target then
        -- A retained type can stay unchanged even if a definition is given
        -- a different value. Check both, using only the listed renamings.
        if auxiliary then
          match ci, other with
          | .defnInfo f, .defnInfo g => body := compareChecked env (relabel f.value) g.value
          | .recInfo f, .recInfo g => body := compareRecursor ren (compareRetained env relabel prior) f g
          | _, _ => body := "unexpected"
        else if !names.contains n then
          match ci, other with
          | .defnInfo f, .defnInfo g => body := compareRetained env relabel prior f.value g.value
          | .recInfo f, .recInfo g => body := compareRecursor ren (compareRetained env relabel prior) f g
          | _, _ => pure ()
        verdict := if kind ci != kind other then "kind"
          else if ci.levelParams != other.levelParams then "levels"
          else if !sameFamily ren ci other then "family"
          else if names.contains n then compareSelected env mapping (fun k => prior[k]?) prior.size ci.type other.type
          else compareRetained env relabel prior ci.type other.type
      IO.println (String.intercalate "\t" [mod,n.toString,target.toString,kind ci,verdict,body])

  let clientNames := (← IO.FS.lines clients).map String.toName
  for n in clientNames do
    unless edges.contains n do throw <| IO.userError s!"Missing client root {n}"
  let reached := closure edges clientNames
  let principal := closure edges #[`PC141.Tensor.from_distributions]
  for (old, target) in names do
    unless edges.contains target do throw <| IO.userError s!"Missing library declaration {target}"
    if let some original := env.find? old then
      let some remote := env.find? target | throw <| IO.userError s!"Missing alias target {target}"
      let levels := original.levelParams.map Level.param
      -- Test the names themselves, including the value of every local
      -- abbreviation, independently of the comparison with the baseline.
      unless (original matches .defnInfo _) && original.levelParams == remote.levelParams &&
          Kernel.isDefEqGuarded env {} original.type remote.type &&
          Kernel.isDefEqGuarded env {} (.const old levels) (.const target levels) do
        throw <| IO.userError s!"Not a definitional alias {old} for {target}"
    let retained := if edges.contains old then "retained" else "removed"
    IO.println (String.intercalate "\t" ["reach", old.toString, target.toString, retained,
      toString (principal.contains target), toString (reached.contains target)])

def main (args : List String) : IO Unit :=
  match args with
  | "compare" :: folder :: tensors :: stage :: aliases :: clients :: mods =>
    compareBaseline folder tensors stage aliases clients mods
  | "overlap" :: aliases :: mods => auditOverlap aliases mods
  | _ => throw <| IO.userError "Expected overlap or compare"

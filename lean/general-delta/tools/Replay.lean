import Lean
import Lean.Replay

/-!
Adapted from trimodular/tools/Replay.lean at cf98bf2cb95a51aec74b015222ebb02f5e083db8.
The inventory is scoped to the two local module trees. Imported dependencies
are included in the transitive closure of checked declarations.

# Replay declaration closures from an empty kernel environment

Run with `lake env lean --run tools/Replay.lean Module Name ...`
from general-delta/. The arguments after Module must be declaration
names in the compiled environment. Alternatively use
`lake env lean --run tools/Replay.lean Module --endpoints-file PATH`
with one name per line. This tool is separate from the proofs.

The imported environment supplies unchecked candidates. The destination
kernel starts empty. Include the types and proof bodies, opaque bodies,
constructors, mutual inductives and recursor dependencies. Disallow all
extra axiom declarations. Compare the selected foundational axioms, used
kernel primitives and their dependencies with a separate import of Init. Require
every selected constant to be in the replayed kernel. Use Lean's own constructor and recursor checks.
If GENERAL_DELTA_PROOF_GRAPH is set, write the dependency edges there as JSON
lines. Set GENERAL_DELTA_REPLAY_INVENTORY to include the remaining development.
Only a successful exit establishes the replay result.
-/

open Lean

private def needed (ci : ConstantInfo) : NameSet :=
  let direct := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo v => v.all.foldl (fun s n ↦ s.insert n) direct
  | .ctorInfo v => direct.insert v.induct
  | .quotInfo _ => direct.insert `Eq
  | _ => direct

private def exportEdges (env : Environment) (group : Std.HashMap Name ConstantInfo)
    (path : System.FilePath) : IO Unit := do
  IO.FS.withFile path .write fun out ↦ do
    for (n,ci) in group do
      let some idx := env.getModuleIdxFor? n | throw <| .userError s!"missing module for {n}"
      let mod := env.header.moduleNames[idx.toNat]!
      let edges := (needed ci).toList.map Name.toString
      let row := Json.arr #[toJson n.toString, toJson mod.toString, toJson edges]
      out.putStrLn row.compress

private def gather (env : Environment) (names : List Name) (report := true) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut pending := names
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if selected.contains n then continue
    let some ci := env.find? n | throw <| .userError s!"missing constant {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| .userError s!"unsafe or partial dependency {n}"
    selected := selected.insert n ci
    for d in needed ci do
      if !selected.contains d then pending := d :: pending
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| .userError s!"unexpected axiom {n}"
      if report then IO.println s!"axiom {n}"
    | _ => pure ()
  return selected

private def foundations (group : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut used := []
  for (n,ci) in group do
    if let .axiomInfo _ := ci then used := n :: used
  -- The list follows primitiveTargets in the pinned Lake comparator.
  -- Check exactly the ones reached by this replay, including their dependencies.
  let primitives : List Name := [
    ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce,
    ``Nat, ``String, ``String.mk, ``Char, ``optParam, ``autoParam,
    ``semiOutParam, ``outParam]
  for n in primitives do
    if group.contains n then used := n :: used
  if used.isEmpty then return
  let core ← importModules #[{module := `Init}] {}
  let reference ← gather core used false
  for (n,ci) in reference do
    unless group[n]? == some ci do
      throw <| .userError s!"foundation mismatch at {n}"
  IO.println s!"Matched {reference.size} foundational declarations against Init."

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

private def relevant (n : Name) : Bool :=
  let s := n.toString
  ["GeneralDeltaIP.", "GeneralDeltaChallenges.", "GeneralDeltaStandalone"].any (fun x ↦ s.startsWith x)

/-- Enumerate the full imported proof development, even private theorems
and examples not used by an advertised endpoint. Lean generates partial copies of
recursive definitions and unsafe object-tag readers. Check the definitions
and list these copies separately. The gather pass rejects *any* dependency
on a runtime copy, even indirectly. -/
private def inventory (env : Environment) (file : System.FilePath) : IO (List Name) := do
  let modules := env.header.moduleNames
  let includeModule := modules.map relevant
  let mut names := []
  let mut count := 0
  let mut theorems := 0
  let mut aux := 0
  let out ← IO.FS.Handle.mk file .write
  for (n,ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    if !includeModule[idx.toNat]! then continue
    let mod := modules[idx.toNat]!
    let mut owner := ""
    if ci.isUnsafe || ci.isPartial then
      let associated := match n with
        | .str (.str _ "ctorIdx") "_impl" => if ci.isUnsafe then some n.getPrefix else none
        | _ => if ci.isPartial then Compiler.isUnsafeRecName? n else none
      let some src := associated |
        throw <| .userError s!"unexpected partial or unsafe declaration {n}"
      let some parent := env.find? src | throw <| .userError s!"missing definition for {n}"
      unless ci.type == parent.type && !parent.isPartial && !parent.isUnsafe &&
          env.getModuleIdxFor? src == some idx do
        throw <| .userError s!"unexpected runtime copy {n}"
      owner := src.toString
      aux := aux + 1
    else
      names := n :: names
      count := count + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
    let row := Json.arr #[toJson n.toString, toJson mod.toString, toJson (kind ci), toJson owner]
    out.putStrLn row.compress
  out.flush
  IO.println s!"Full inventory: {count} logical declarations, {theorems} theorems, {aux} runtime copies"
  return names

/-- Multiple modules may generate the same equation theorem. Imported names
identify one logical constant. Also inspect all occurrences on disk, including
any *other* proofs of that same type. Retain their full dependencies. -/
private def repeats (env : Environment) (file : System.FilePath) :
    IO (List TheoremVal × List Name) := do
  let modules := env.header.moduleNames
  let out ← IO.FS.Handle.mk file .write
  let mut extra := []
  let mut deps := []
  let mut copies := 0
  for mod in modules, data in env.header.moduleData, i in [:modules.size] do
    if !relevant mod then continue
    for ci in data.constants do
      let n := ci.name
      let some j := env.getModuleIdxFor? n | throw <| .userError s!"no owner for {n}"
      let some current := env.find? n | throw <| .userError s!"unavailable {n}"
      if j.toNat == i && ci == current then continue
      let .thmInfo t := ci | throw <| .userError s!"repeated non-theorem {n}"
      let .thmInfo base := current | throw <| .userError s!"different declaration kind {n}"
      unless t.type == base.type && t.levelParams == base.levelParams && t.all == base.all do
        throw <| .userError s!"conflicting statement {n}"
      if j.toNat != i then copies := copies + 1
      deps := n :: deps
      let different := ci != current
      let needed := if different then (needed ci).toList else []
      if different then
        if needed.contains n then throw <| .userError s!"self-dependent copy of {n}"
        extra := t :: extra
        deps := needed ++ deps
      let row := Json.arr #[toJson n.toString, toJson mod.toString,
        toJson modules[j.toNat]!.toString, toJson different, toJson (needed.map Name.toString)]
      out.putStrLn row.compress
  out.flush
  IO.println s!"Repeated theorem occurrences: {copies}. Alternate bodies: {extra.length}."
  return (extra, deps)

/-- Add an alternate proof under a fresh name without rewriting its type
or body. No previous or subsequent theorem can refer to the temporary name. -/
private def verifyAlternates (env : Kernel.Environment) (proofs : List TheoremVal) : IO Unit := do
  for t in proofs do
    let fresh := `_GeneralDeltaVerify.alternate
    let decl := Declaration.thmDecl { t with name := fresh, all := [fresh] }
    match env.addDeclCore 0 0 decl (cancelTk? := none) with
    | .ok _ => pure ()
    | .error _ => throw <| .userError s!"kernel rejected alternate proof of {t.name}"
  IO.println s!"Alternate theorem bodies rechecked: {proofs.length}."

/-- The standalone goal has a named equality. Open propositions have no proof
slot and are checked for independence just like the paired propositions. -/
private def checkChallenge (env : Environment) (dir : System.FilePath) : IO Unit := do
  let owner (n : Name) : IO Name := do
    let some idx := env.getModuleIdxFor? n | throw <| .userError s!"no module for {n}"
    return env.header.moduleNames[idx.toNat]!
  unless (← owner `challengeGeneralDelta) == `GeneralDeltaStandalone do
    throw <| .userError "challenge does not come from the stand-alone file"
  let some (.defnInfo statement) := env.find? `challengeGeneralDelta |
    throw <| .userError "missing standalone definition"
  let some (.thmInfo contract) := env.find? `challengeGeneralDelta_eq |
    throw <| .userError "missing standalone equality theorem"
  let target := mkApp3 (mkConst ``Eq [.succ .zero]) (mkSort .zero)
    (mkConst `challengeGeneralDelta) (mkConst `GroupOptimization.GeneralDeltaIP.Astra.LabelledIP)
  unless statement.type == mkSort .zero && statement.levelParams.isEmpty &&
      (← owner `challengeGeneralDelta_eq) == `GeneralDeltaStandalone &&
      contract.type == target && contract.levelParams.isEmpty do
    throw <| .userError "wrong equality between the expanded and named challenge"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `GeneralDeltaStandalone then
      for imp in data.imports do
        unless [`Init, `GeneralDeltaChallenges.AstraMain].contains imp.module do
          throw <| .userError s!"unexpected challenge import {imp.module}"
      for ci in data.constants do
        -- The expanded three-way status test generates one local matcher.
        unless [`challengeGeneralDelta, `challengeGeneralDelta_eq, `challengeGeneralDelta.match_1].contains ci.name do
          throw <| .userError s!"unexpected standalone declaration {ci.name}"
  let decls ← gather env [`challengeGeneralDelta, `challengeGeneralDelta_eq] false
  unless decls.contains `challengeGeneralDelta.match_1 do
    throw <| .userError "expected the answer matcher in the challenge closure"
  for (n,_) in decls do
    let mod ← owner n
    if mod.toString.startsWith "GeneralDeltaIP." then
      throw <| .userError s!"challenge depends on solution module {mod} via {n}"
  IO.println s!"Verified the independent challenge and equality ({decls.size} declarations)."
  let contracts ← IO.FS.lines (dir / "Contracts")
  let mut names : NameSet := {}
  let mut statements := []
  let mut proofs : Nat := 0
  let mut hasChallenge := false
  for row in contracts do
    let [p, m, t, s, status] := row.splitOn "\t" | throw <| .userError s!"bad row {row}"
    let statement := p.toName
    unless m.startsWith "GeneralDeltaChallenges." && !names.contains statement do
      throw <| .userError s!"misplaced or repeated statement in {row}"
    names := names.insert statement
    statements := statement :: statements
    let some (.defnInfo prop) := env.find? statement |
      throw <| .userError s!"missing proposition {statement}"
    unless (← owner statement) == m.toName && prop.type == mkSort .zero &&
        prop.levelParams.isEmpty do
      throw <| .userError s!"unexpected proposition {statement}"
    if statement == `GroupOptimization.GeneralDeltaIP.Astra.LabelledIP then
      unless status == "OPEN" || status == "PROVED" do
        throw <| .userError "a reduction cannot discharge the main challenge"
      hasChallenge := true
    if status == "OPEN" then
      unless t == "-" && s == "-" do throw <| .userError s!"unexpected proof in {row}"
      IO.println s!"Open goal {statement}."
      continue
    let solution := t.toName
    unless (status == "PROVED" || status == "REDUCTION") &&
        s.startsWith "GeneralDeltaIP." && !names.contains solution do
      throw <| .userError s!"misplaced or repeated proof in {row}"
    names := names.insert solution
    let some (.thmInfo result) := env.find? solution |
      throw <| .userError s!"missing theorem {solution}"
    unless (← owner solution) == s.toName && result.type == mkConst statement &&
        result.levelParams.isEmpty do
      throw <| .userError s!"unexpected module or statement for {solution}"
    proofs := proofs + 1
    IO.println s!"Checked {solution} against {statement}."
  unless hasChallenge && proofs > 0 do
    throw <| .userError "expected the labelled Δ-modular challenge and at least one checked proof"
  -- Check the union once. A forbidden dependency of any individual
  -- statement would belong to this closure.
  let deps ← gather env statements false
  for (n,_) in deps do
    let mod ← owner n
    if mod.toString.startsWith "GeneralDeltaIP." ||
        mod == `GeneralDeltaStandalone then
      throw <| .userError s!"statement depends on {mod} via {n}"
  IO.println s!"Checked {statements.length} independent propositions ({deps.size} dependencies)."

/-- Keep long lists out of the operating system command line. A file
contains only the endpoint names, one per line, never replay options. -/
private def replayNames (args : List String) : IO (List String) := do
  match args with
  | ["--endpoints-file", path] =>
    let lines ← IO.FS.lines path
    if lines.isEmpty then throw <| .userError "empty endpoint list"
    let mut seen : NameSet := {}
    for s in lines do
      let n := s.toName
      if s.isEmpty || s.startsWith "--" || s.toList.any Char.isWhitespace ||
          n.isAnonymous || seen.contains n then
        throw <| .userError s!"invalid or repeated replay endpoint: {s}"
      seen := seen.insert n
    return lines.toList
  | [] => throw <| .userError "provide at least one declaration"
  | _ =>
    if args.any (·.startsWith "--") then
      throw <| .userError "expected declaration names or --endpoints-file PATH"
    return args

def main (args : List String) : IO Unit := do
  let m :: rest := args | throw <| .userError "expected Module Theorem ..."
  let checkOnly := rest == ["--check-only"]
  let ts ← if checkOnly then pure [] else replayNames rest
  initSearchPath (← findSysroot)
  let challengeDir ← IO.getEnv "GENERAL_DELTA_CHALLENGE_DIR"
  let mut mods : Array Import := #[{module := m.toName}]
  if let some dir := challengeDir then
    searchPathRef.modify (fun path ↦ System.FilePath.mk dir :: path)
    mods := mods.push {module := `GeneralDeltaStandalone}
  else if checkOnly then
    throw <| .userError "missing challenge directory"
  let env ← importModules mods {}
  if let some dir := challengeDir then checkChallenge env dir
  let names := ts.map String.toName
  for n in names do
    match env.find? n with
    | some (.thmInfo _) | some (.defnInfo _) | some (.inductInfo _) => pure ()
    | _ => throw <| .userError s!"expected theorem, definition or inductive {n}"
  let selected ← gather env names
  IO.println s!"{m}   {selected.size} declarations for {names.length} endpoints"
  (← IO.getStdout).flush
  let (group,alts) ← if let some path ← IO.getEnv "GENERAL_DELTA_REPLAY_INVENTORY" then do
    let extra ← inventory env path
    let (proofs,deps) ← repeats env (path ++ ".repeats")
    let more := if challengeDir.isSome then [`challengeGeneralDelta, `challengeGeneralDelta_eq] else []
    let all ← gather env (names ++ extra ++ deps ++ more) false
    IO.println s!"Extended kernel replay: {all.size} declarations"
    pure (all,proofs)
  else pure (selected,[])
  foundations group
  if let some path ← IO.getEnv "GENERAL_DELTA_PROOF_GRAPH" then
    exportEdges env group path
  (← IO.getStdout).flush
  if checkOnly then
    IO.println "Verified declarations, types and transitive axioms without kernel replay."
    return
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay group
  for (n,_) in group do
    unless (fresh.find? n).isSome do throw <| .userError s!"kernel omitted {n}"
  if (← IO.getEnv "GENERAL_DELTA_REPLAY_INVENTORY").isSome then verifyAlternates fresh alts
  for n in names do IO.println s!"replayed {n}"

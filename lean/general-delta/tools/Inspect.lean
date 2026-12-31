import Lean
import GeneralDeltaIP.All
import GeneralDeltaStandalone

/-!
Adapted from trimodular/tools/Inspect.lean at cf98bf2cb95a51aec74b015222ebb02f5e083db8.
The inventory covers the two local module trees. SourceTypes also includes
the standalone challenge and its named equality. Imported dependencies are
included in the transitive closure of checked declarations.

# Names, locations, types and transitive axioms of public declarations

Run from `general-delta/` after building `GeneralDeltaIP.All`. This is an inspection
tool, separate from the development. The input is a line-oriented file
of declaration names written by `audit.py`.
-/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option pp.proofs true
set_option pp.maxSteps 100000

run_cmd do
  let env ← getEnv
  let input ← IO.FS.readFile ".lake/general-delta-audit/Endpoints"
  let mut result : Array Json := #[]
  let mut endpointSigs : NameMap String := {}
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let name := line.toName
    let some c := env.find? name | throwError "Missing endpoint {name}"
    if c.isPartial || c.isUnsafe then throwError "Untrusted endpoint {name}"
    let kind ← match c with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | .inductInfo _ => pure "inductive"
      | _ => throwError "Not a theorem, definition or inductive {name}"
    let some idx := env.getModuleIdxFor? name | throwError "No module for {name}"
    let mod := env.header.moduleNames[idx.toNat]!
    let some loc ← findDeclarationRanges? name | throwError "No source range for {name}"
    let sig ← liftTermElabM do
      let fmt ← PrettyPrinter.ppSignature name
      return fmt.fmt.pretty 100
    endpointSigs := endpointSigs.insert name sig
    let axioms := (← collectAxioms name).map Name.toString
    result := result.push <| Json.mkObj [
      ("name", toJson line), ("kind", toJson kind), ("module", toJson mod.toString),
      ("line", toJson loc.selectionRange.pos.line), ("first_line", toJson loc.range.pos.line),
      ("last_line", toJson loc.range.endPos.line), ("signature", toJson sig),
      ("axioms", toJson (axioms.qsort (· < ·)))]
  IO.FS.writeFile ".lake/general-delta-audit/Endpoints.json" (Json.arr result).pretty
  IO.println s!"Inspected {result.size} public declarations."
  -- Match source headers with the compiler's exact names and locations,
  -- even when the last name component occurs in multiple namespaces.
  let src ← IO.FS.Handle.mk ".lake/general-delta-audit/Sources.jsonl" .write
  let types ← IO.FS.Handle.mk ".lake/general-delta-audit/SourceTypes.jsonl" .write
  let mut standaloneCount := 0
  let modules := env.header.moduleNames
  let useModule := modules.map fun m ↦
    ["GeneralDeltaIP.", "GeneralDeltaChallenges."].any (fun p ↦ m.toString.startsWith p)
  for (n,ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let standalone := modules[i.toNat]! == `GeneralDeltaStandalone
    if standalone then
      unless [`challengeGeneralDelta, `challengeGeneralDelta_eq].contains n do continue
    else if !useModule[i.toNat]! then continue
    let some loc ← findDeclarationRanges? n | continue
    let k := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | _ => "other"
    let fields := #[toJson n.toString, toJson (privateToUserName n).toString,
      toJson modules[i.toNat]!.toString, toJson loc.selectionRange.pos.line, toJson k]
    let last := toJson loc.range.endPos.line
    unless standalone do
      src.putStrLn (Json.arr (fields.push last)).compress
    if k == "other" || ci.isPartial || ci.isUnsafe then continue
    let sig ← match endpointSigs.find? n with
      | some s => pure s
      | none => liftTermElabM do
        let fmt ← PrettyPrinter.ppSignature n
        return fmt.fmt.pretty 100
    types.putStrLn (Json.arr (fields ++ #[toJson loc.range.pos.line, last, toJson sig])).compress
    if standalone then standaloneCount := standaloneCount + 1
  src.flush
  types.flush
  unless standaloneCount == 2 do throwError "Missing standalone challenge signatures"
  if let some archive ← IO.getEnv "GENERAL_DELTA_AXIOM_INVENTORY" then
    let out ← IO.FS.Handle.mk archive .write
    for (n,_) in env.constants do
      let some i := env.getModuleIdxFor? n | continue
      if !useModule[i.toNat]! then continue
      let axs := (← collectAxioms n).map Name.toString
      let row := Json.arr #[toJson n.toString, toJson modules[i.toNat]!.toString, toJson axs]
      out.putStrLn row.compress
    out.flush

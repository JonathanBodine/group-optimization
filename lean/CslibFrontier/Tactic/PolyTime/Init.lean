/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.LogSpace.Init
public import Mathlib.Tactic.FunProp

/-!
# Shared rule sets and named efficiency certificates

`polytime` searches the Aesop rule set `PolyTime`. A certificate for a named program is registered
with `@[program_certificate]`. Certificates are indexed by their efficiency predicate and by the
constant at the head of the program, looking through an output encoding. A goal's certificates
are looked up using its own program head, so similarly implemented algorithms do not unfold into
each other's rules.
Certificates are also registered with `fun_prop`, reusing any existing global registration, so the
same annotation supports calls inside larger functional programs without duplicating search rules.
Parameterized `IsPPT` certificates are uncurried to the definitionally equal `IsPPTOn` statement
before registration, keeping both tactic interfaces on the same encoded-input contract.

The certificate index is adapted from the cslib `crypto` branch. The computation predicates use
separate input and output encodings. `Tactic.PPT` combines the `PPT` and `PolyTime`
rule sets for closed probabilistic programs; machine witnesses remain behind their certificates.

## Main definitions

* `program_certificate`: register a named efficiency theorem before its implementation unfolds.

Aesop's index cannot see inside the program, which is a function, so the lookup is a single tactic
rule for each efficiency predicate rather than one `apply` rule for each certificate.

## References

Adapted from Cslib/Tactic/PolyTime/Init.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, sharing routine-call matching between both tactics.
-/

public section

declare_aesop_rule_sets [PolyTime, PPT]

end

public meta section

open Lean Meta Elab Tactic

namespace Cslib.Tactic

/-- The constant naming a program body, and whether it was found under an output encoding. An
application of an encoding is looked through, and so is `List.replicate n true`, the simp-normal
form of a unary encoding. -/
def programHead? (body : Expr) : Option (Name × Bool) :=
  let body := body.consumeMData
  if body.isAppOf `DFunLike.coe then
    body.getAppArgs.back!.consumeMData.getAppFn.constName?.map (·, true)
  else if body.isAppOfArity ``List.replicate 3 && body.getAppArgs.back!.isConstOf ``Bool.true then
    body.getAppArgs[1]!.consumeMData.getAppFn.constName?.map (·, true)
  else
    body.getAppFn.constName?.map (·, false)

/-- The efficiency predicate and program head of an efficiency statement, and whether the program
returns its result under an encoding. `IsPPT` statements are indexed under `IsPPTOn`, which they
unfold to. A certificate stated under an encoding only applies to goals stated the same way. -/
def efficiencyKey (statement : Expr) : MetaM (Name × Name × Bool) := do
  let statement := statement.consumeMData
  let some predicate := statement.getAppFn.constName?
    | throwError "expected an efficiency statement"
  unless predicate == `Turing.MultiTapeTM.ComputableInPolyTime ||
      predicate == `Turing.MultiTapeTM.ComputableTidilyInPolyTime ||
      predicate == `Turing.MultiTapeTM.ComputableInLogSpace ||
      predicate == `Cslib.Probability.IsPPTOn || predicate == `Cslib.Probability.IsPPT do
    throwError "unsupported efficiency predicate `{predicate}` for `program_certificate`; \
      expected TM polynomial time or logarithmic space, or PPT"
  let argument := if predicate == `Turing.MultiTapeTM.ComputableTidilyInPolyTime ||
      predicate == `Turing.MultiTapeTM.ComputableInLogSpace ||
      predicate == `Turing.MultiTapeTM.ComputableInPolyTime then
    statement.getAppArgs[2]! else statement.getAppArgs.back!
  let program ← Core.betaReduce (← etaExpand argument)
  let some (head, encoded) ← lambdaTelescope program fun _ body => pure (programHead? body)
    | throwError "the program body is not an application of a constant"
  let predicate := if predicate == `Cslib.Probability.IsPPT then
    `Cslib.Probability.IsPPTOn else predicate
  return (predicate, head, encoded)

/-- Expose parameterized PPT in a certificate's premises and conclusion for encoded-input
automation. The generated theorem is definitionally the original proof. -/
private def encodedCertificate (declName : Name) : MetaM Name := do
  let info ← getConstInfo declName
  let type ← deltaExpand info.type (· == `Cslib.Probability.IsPPT)
  if type == info.type then return declName
  let name ← mkFreshUserName (declName ++ `_pptOn)
  addDecl <| .thmDecl {
    name
    levelParams := info.levelParams
    type
    value := mkConst declName (info.levelParams.map Level.param) }
  return name

/-- Registered certificates, indexed by efficiency predicate and program head. Each certificate
carries the hypotheses to solve as soon as it is applied. -/
initialize certificateExt : SimpleScopedEnvExtension ((Name × Name × Bool) × Name × Array Name)
    (Std.HashMap (Name × Name × Bool) (Array (Name × Array Name))) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun certificates (key, entry) =>
      certificates.insert key ((certificates.getD key #[]).push entry)
    initial := {}
  }

/-- Check persistent entries rather than the active index: a local or scoped registration must
not suppress a registration that remains available after leaving its scope. -/
private def hasGlobalEntry {α σ : Type} (ext : SimpleScopedEnvExtension α σ)
    (name : α → Name) (decl : Name) : CoreM Bool := do
  let state := ext.ext.toEnvExtension.getState (← getEnv)
  let isEntry : ScopedEnvExtension.Entry α → Bool
    | .global entry => name entry == decl
    | .scoped _ _ => false
  return state.state.newEntries.any isEntry || state.importedEntries.any (·.any isEntry)

open Mathlib.Meta.FunProp in
/-- Preserve an existing `fun_prop` entry, including its priority. Distinct certificates for the
same function are still registered independently. -/
private def hasGlobalFunProp (decl : Name) : CoreM Bool := do
  return (← hasGlobalEntry functionTheoremsExt (·.thmOrigin.name) decl) ||
    (← hasGlobalEntry lambdaTheoremsExt (·.thmName) decl) ||
    (← hasGlobalEntry morTheoremsExt (·.thmName) decl) ||
    (← hasGlobalEntry transitionTheoremsExt (·.thmName) decl)

/-- `@[program_certificate]` registers an efficiency certificate for `polytime`, `logspace`
and `ppt`. Its conclusion must be a `ComputableInPolyTime`, `ComputableTidilyInPolyTime`,
`ComputableInLogSpace`, `IsPPTOn` or `IsPPT` statement. The indexed argument must apply
a constant, possibly under an output encoding. Other predicates are rejected rather than indexed
by an unrelated final argument. Word-RAM efficiency statements are `fun_prop` predicates; tag
their certificates `@[fun_prop]` instead.
Certificates are also registered with `fun_prop` for use in larger compositions, unless the same
declaration already has a global registration.

`@[program_certificate h₁ … hₙ]` additionally solves the hypotheses `h₁ … hₙ` immediately after the
certificate is applied. This is needed when such a hypothesis determines an encoding that other
hypotheses mention, so that proof search does not reach those goals with the encoding unknown. -/
syntax (name := programCertificate) "program_certificate" (ppSpace ident)* : attr

initialize registerBuiltinAttribute {
  name := `programCertificate
  descr := "an efficiency certificate indexed by predicate and program head"
  applicationTime := .afterCompilation
  add := fun declName stx kind => do
    unless stx.isOfKind ``programCertificate do throwUnsupportedSyntax
    let eager := stx[1].getArgs.map (·.getId)
    let (certificate, key) ← MetaM.run' do
      let certificate ← encodedCertificate declName
      let key ← forallTelescope (← getConstInfo certificate).type fun _ conclusion =>
        efficiencyKey conclusion
      return (certificate, key)
    if key.1 == `Turing.MultiTapeTM.ComputableTidilyInPolyTime ||
        key.1 == `Turing.MultiTapeTM.ComputableInPolyTime ||
        key.1 == `Turing.MultiTapeTM.ComputableInLogSpace ||
        key.1 == `Cslib.Probability.IsPPTOn then
      unless ← hasGlobalFunProp certificate do
        Attribute.add certificate `fun_prop .missing kind
    certificateExt.add (key, certificate, eager) kind
}

end Cslib.Tactic

module

public import TrimodularChallenges.UnitProgram

/-!
# Proposition 2.3 (prop:unit) · Reduction to a short unit box

Two fixed programs communicate through at most one unit-box answer.
The preparation returns either a skip marker or a tagged instance.
The decoder accepts any correct reply to that particular request.
Neither program can make external calls.
-/

@[expose] public section

namespace GroupOptimization.TrimodularIP

open IP Polyhedra GroupSFM.Machine GroupConstrainedIP

/-- Both dimensions of the query are at most 7mn. The number of words
and the maximum register width are bounded independently of the input
coefficients. The final implication accounts for running the binary
solver as part of a single strongly polynomial program. -/
def ShortUnitReduction : Prop :=
  (∃ (prepare decode : ICode) (d e f g k : ℕ), ∀ I : Instance, RankMinors I.A 3 →
    let s := I.m + I.n
    let b := 7 * I.m * I.n
    (Runs prepare d e s I.input (fun out ↦ out = noResult) ∧
      Solves decode f g s (.pair I.input noResult) I.Correct) ∨
    ∃ (r l : ℕ) (X : UnitBox (Fin r) l) (w : Vec ℤ l),
      r ≤ b ∧ l ≤ b ∧ (overQ X.Q).rank = l ∧ RankMinors X.Q 3 ∧
      (X.encoded w).words ≤ 2 * (b + 2)^2 ∧
      (X.encoded w).width ≤ (s + 2)^k ∧
      Runs prepare d e s I.input (fun out ↦ out = withResult (X.encoded w)) ∧
      ∀ v, X.reply w v → Solves decode f g s (.pair I.input v) I.Correct) ∧
  (UnitBox.BinarySolver → Trimodular)

end GroupOptimization.TrimodularIP

import GeneralDeltaChallenges.AstraTree

/-! # Theorem 1.3. Measuring a finite box by a test loop. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

/-- The test sees only the instance and the current counter. The trace
stops at the first true bit. Time includes the counter, the formation
of each input pair and the quadratic loop overhead. -/
def Measure (p : ICode) (d e W : ℕ) (I : RawBox) : Prop :=
  ∃ t : Fin (W+1) → Cost,
    (∀ j, IExec p (.pair I.input (.idx j.val)) (t j) (.bit (decide (j.val = W))) ∧
      (t j).calls = 0 ∧ (t j).bits ≤ (I.n + I.m + W + I.input.width + 2)^e) ∧
    ((W+2)^2 + ∑ j, ((t j).time + 4 * (I.input.words + W + 10)^2))
      ≤ (I.n + I.m + W + 2)^d

/-- A test loop followed by one fixed tree solver. Neither the budget
nor a root attaining it is supplied. With finite endpoints, the stopping
index comes from the trace. With an infinite endpoint the input includes
the given circuit bound. -/
def TreeAlgorithm : Prop :=
  ∀ D g k : ℕ, 1 ≤ D → 1 ≤ g → ∃ (p q : ICode) (a b d e : ℕ),
    ∀ (I : RawBox) (T : Tree I.n) (F : Range I),
      I.L.m ≤ g → T.promise I.space D k →
      let W := F.width g
      let B := T.budget I.space I.a.val W
      let s := I.n + I.m + T.m + W + B
      match F with
      | .finite .. => ∃ w, Measure p a b w I ∧ w = W ∧
          Solves q d e s (.pair I.input (.pair T.code (.pair (.bit false) (.idx w)))) I.Correct
      | .infinite c _ _ =>
          Solves q d e s (.pair I.input (.pair T.code (.pair (.bit true) (.idx c)))) I.Correct

def SpacesAlongTree : Prop := TreeAlgorithm ∧ criterion

end GroupOptimization.GeneralDeltaIP.Astra.Shore

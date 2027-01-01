import GeneralDeltaChallenges.FlowPrivate

/-! # Definition 12.1. Rational step charges for integral table costs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Balance

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset FlowPrivate

open ResiduePatterns

/-- In Section 16 the explicit table entries are integral. Definition 12.1
permits rational individual step costs, even in this case. -/
def Exchange {G : Type} [AddCommGroup G] (T : Menu G) : Prop :=
  ∀ i j : Fin T.size, ∃ (d : ℕ) (v : Fin d → Triple) (a : Fin d → G) (w : Fin d → ℚ),
    (∑ l, v l) = T.q j - T.q i ∧ (∑ l, a l) = T.h j - T.h i ∧
    (∑ l, w l) = (T.c j : ℚ) - T.c i ∧
    (∀ l, v l ∈ UnitTransferOrZero ∧ ConformalTo (v l) (T.q j - T.q i)) ∧
    ∀ S : Finset (Fin d), ∃ z, T.q z = T.q i + ∑ l ∈ S, v l ∧
      T.h z = T.h i + ∑ l ∈ S, a l ∧ (T.c z : ℚ) ≤ T.c i + ∑ l ∈ S, w l

end GroupOptimization.GeneralDeltaIP.Astra.Balance

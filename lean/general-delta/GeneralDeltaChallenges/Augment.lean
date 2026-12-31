import GeneralDeltaChallenges.Glue

/-! # One marker for a cap-one pair of order one

The order-one case of the local coordinates used in the restoration
argument of c388fcad589b5103. The appended coordinate detects the quotient
of the two saturated binary spaces and is determined by the old labels.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Saturation

def OrderOneAugmentation : Prop :=
  ∀ {ι : Type} [Fintype ι] (S P : Submodule ℚ (ι → ℚ)), S ≤ P →
    Cap.AtMost S 1 → Cap.AtMost P 1 →
    Module.finrank ℚ P = Module.finrank ℚ S + 1 →
    ∃ B : Submodule (ZMod 2) (ι ⊕ Unit → ZMod 2),
      Binary.Regular B ∧ Binary.Nonloop B (.inr ()) ∧
      Replication.copies B Sum.inl = modTwo P ∧
      (∀ x : ι → ZMod 2, Sum.elim x (0 : Unit → ZMod 2) ∈ B ↔ x ∈ modTwo S) ∧
      (∀ b : Unit → ZMod 2, Sum.elim (0 : ι → ZMod 2) b ∈ B → b = 0)

end GroupOptimization.GeneralDeltaIP

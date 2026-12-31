import GeneralDeltaIP.Width.Balanced
import GeneralDeltaIP.Minimum.Assembly

/-! # Controlled witnesses of simultaneously large distance and width -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module

/-- A distance larger than `3 * g k` requires more labels than a
controlled width-`k` layout permits. -/
theorem branchFamily : BranchFamily := by
  intro hbad
  obtain ⟨D, g, hD, hg, hp, hex⟩ := Minimum.obstructionFamily hbad
  refine ⟨D, g, hD, hg, hp, ?_⟩
  intro k
  obtain ⟨ι, i, L, hm, hall⟩ := hex (k + 3 * g k + 1)
  refine ⟨ι, i, L, hm.1, ?_⟩
  intro U hU
  obtain ⟨hd, ht, hc⟩ := hall U hU
  refine ⟨by omega, ht, hc, ?_⟩
  by_contra! hw
  have hu : regularDistance U ≤ Nat.card ι := by
    apply (regularDistance_le_finrank U).trans
    rw [Nat.card_eq_fintype_card, ← finrank_pi (R := ZMod 2)]
    exact U.finrank_le
  have := card_le_three_mul_of_controlled U g hg hp hc
  have := hg hw.le
  omega

end GroupOptimization.GeneralDeltaIP.Binary

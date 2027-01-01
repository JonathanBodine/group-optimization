import GeneralDeltaChallenges.Paper3Replacement
import GeneralDeltaIP.Paper3.FlagWidth
import GeneralDeltaIP.Minimum.Cut
import GeneralDeltaIP.Minimum.Shore

/-! # Uniform cut concentration for minimum witnesses (Corollary 3.5) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Saturation Cap Minimum

theorem concentration : Concentration := by
  classical
  rintro D hd ⟨a, ha⟩
  obtain ⟨g, hg, hp, hs⟩ := shoreBound D
  refine ⟨g, hg, hp, fun b ↦ ⟨2 * (2 * a + b + 2 * Nat.log 2 D) + 1, ?_⟩⟩
  intro j hj E _ L hm A _ _ hcut
  have hA : ∀ {I : Type} [Fintype I] (V : Submodule ℚ (I → ℚ)), rho V < D → d₂ V ≤ a :=
    fun V hv ↦ (regularDistance_le_regularCost _).trans (ha V hv)
  rw [min_eq_right (cut_bound L A).1] at hcut
  obtain ⟨ho, _, hx, _, hy, h⟩ :=
    (hm.low_cuts (w := b) hd hA hj).2 A hcut
  have bound := hg (ho.symm.trans_le hcut)
  refine ⟨ho.symm, ?_⟩
  rcases h with ⟨p, s, q, t, hr, ht⟩ | ⟨p, s, q, t, hr, ht⟩
  · refine .inr ⟨?_, q, t, hr, ht, p, s⟩
    have h' := hs j L hm Aᶜ (rho_le_iff.mp t.le) hr hy (by rw [compl_compl]; exact hx)
    rw [cutOrder_compl] at h'
    exact h'.trans bound
  · exact .inl ⟨(hs j L hm A (rho_le_iff.mp t.le) hr hx hy).trans bound, q, t, hr, ht, p, s⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3

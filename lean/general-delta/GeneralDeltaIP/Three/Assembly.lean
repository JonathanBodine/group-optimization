import GeneralDeltaIP.Three.Estimate

/-! # Equivalence of the two restoration problems -/

namespace GroupOptimization.GeneralDeltaIP.Three

open Cap

theorem of_all (h : Core.Restoration) : Restoration := by
  intro D hD b
  obtain ⟨a,ha⟩ := h D hD b
  exact ⟨a,fun L hL _ hb ↦ ha L hL hb⟩

theorem Restoration.all (h : Restoration) : Core.Restoration := by
  intro D hD b
  obtain ⟨a,ha⟩ := h D hD b
  refine ⟨2 ^ (D - 1) * (max 1 a + 1) - 1,?_⟩
  intro ι _ L hL hb
  have ht : Bound L a := by
    intro κ _ M hm hc
    exact ha M (hm.rho_le.trans hL) hc (fun N hn ↦ hb N (hm.trans hn))
  have := (estimate L a ht).trans (power hL)
  omega

theorem equivalence : Equivalence := by
  have h : Core.Restoration ↔ Restoration := ⟨of_all,Restoration.all⟩
  exact ⟨h,Core.equivalence.symm.trans h⟩

end GroupOptimization.GeneralDeltaIP.Three

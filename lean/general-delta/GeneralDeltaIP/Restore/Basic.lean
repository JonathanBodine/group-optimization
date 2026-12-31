import GeneralDeltaIP.Restore.Covers

/-! # A single repair controls arbitrarily many nested binary gluings -/

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {C : Submodule (ZMod 2) (ι → ZMod 2)} {U : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Expansion.comparison (h : Expansion C U) (R : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Regular R) :
    ∃ T, Regular T ∧ deficit U T ≤ deficit C R + 3 * deficit R C ∧
      deficit T U ≤ deficit R C := by
  let F := {f | SparseEquation 3 f ∧ C ≤ LinearMap.ker f}
  obtain ⟨_,_,ht,_,hf,hu,hv⟩ := sparseRepair C R 3 F hr fun _ hf ↦ hf
  obtain ⟨T,hT,_,hp,hq⟩ := h.transport ht fun f h₁ h₂ ↦ hf f ⟨h₁,h₂⟩
  exact ⟨T,hT,hp.trans hu,hq.trans hv⟩

theorem Expansion.bound (h : Expansion C U) :
    regularDistance U ≤ 4 * regularDistance C := by
  obtain ⟨R,hr,he⟩ := exists_closest C
  obtain ⟨T,hT,h₁,h₂⟩ := h.comparison R hr
  refine (hT.bound U).trans ?_
  rw [distance_eq_max_deficit] at he ⊢
  omega

theorem nestedRestoration : NestedRestoration := by
  intro ι κ _ _ C U h
  exact ⟨h.comparison,h.bound⟩

end GroupOptimization.GeneralDeltaIP.Binary

import GeneralDeltaIP.Separation.Rank

/-! # Relabelling an arbitrary cut by its two shores

The maps on sections are the actual coordinate restrictions. This allows
the two exactness assumptions to pass directly to the disjoint sum.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Separation

open Binary Saturation Replication Module

variable {K ι : Type} [Field K] (L : Submodule K (ι → K)) (X : Set ι)
  [DecidablePred (· ∈ X)]

theorem left_relabel : left (copies L (Equiv.Set.sumCompl X)) = sectionSpace L X := by
  ext x
  rw [left, Submodule.mem_comap, mem_copies, mem_sectionSpace]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, funext fun i => congrFun he (.inr i), funext fun i => congrFun he (.inl i)⟩
  · rintro ⟨u, hu, h0, rfl⟩
    refine ⟨u, hu, ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun h0 i

theorem right_relabel : right (copies L (Equiv.Set.sumCompl X)) = sectionSpace L Xᶜ := by
  ext x
  rw [right, Submodule.mem_comap, mem_copies, mem_sectionSpace, compl_compl]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, funext fun i => congrFun he (.inl i), funext fun i => congrFun he (.inr i)⟩
  · rintro ⟨u, hu, h0, rfl⟩
    refine ⟨u, hu, ?_⟩
    funext i
    cases i with
    | inl i => exact congrFun h0 i
    | inr i => rfl

theorem copies_inl_relabel :
    copies (copies L (Equiv.Set.sumCompl X)) Sum.inl = project L X := by
  rw [copies_comp]
  rfl

theorem copies_inr_relabel :
    copies (copies L (Equiv.Set.sumCompl X)) Sum.inr = project L Xᶜ := by
  rw [copies_comp]
  rfl

theorem rank_relabel [Fintype ι] :
    finrank K (copies L (Equiv.Set.sumCompl X)) =
      finrank K (left (copies L (Equiv.Set.sumCompl X))) +
      finrank K (right (copies L (Equiv.Set.sumCompl X))) + cutOrder L X := by
  rw [left_relabel, right_relabel, ← rank_sections]
  exact (Submodule.equivMapOfInjective _
    (read_injective (Equiv.Set.sumCompl X).surjective) L).finrank_eq.symm

theorem exact_relabel (L : Submodule ℚ (ι → ℚ)) (X : Set ι) [DecidablePred (· ∈ X)]
    (hleft : sectionSpace (modTwo L) X = modTwo (sectionSpace L X))
    (hright : sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ)) :
    Exact (copies L (Equiv.Set.sumCompl X)) := by
  rw [Exact, modTwo_copies (Equiv.Set.sumCompl X).surjective, left_relabel, left_relabel,
    right_relabel, right_relabel, hleft, hright]
  exact ⟨rfl, rfl⟩

end GroupOptimization.GeneralDeltaIP.Separation

import GeneralDeltaChallenges.BlockWidthRestrict

/-! # Cell sizes and shapes after restricting to a family of cells -/

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Binary Block Device

private theorem absent {E C : Type} {t : E → C} {X : Set C} {i : C}
    (out : i ∉ X) : fiber (within t X) i = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro e he
  exact out ((show t e.val = i from he) ▸ (show t e.val ∈ X from e.property))

theorem withinSize : WithinSize := by
  intro E C _ t X b size i
  by_cases hi : i ∈ X
  · refine le_trans ?_ (size i hi)
    exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h ↦ h) Subtype.val_injective.injOn
  simp [absent hi]

theorem withinCells : WithinCells := by
  intro M C V s X shape i
  by_cases hi : i ∈ X
  · rcases shape i with small | ⟨e,inj,all,even⟩
    · exact .inl fun _ hx _ hy ↦ Subtype.ext (small hx hy)
    have tag (j) : s (e j) = i := all.subset ⟨j,rfl⟩
    let d : Fin 3 → ↥(s ⁻¹' X) := fun j ↦ ⟨e j,show s (e j) ∈ X from (tag j).symm ▸ hi⟩
    refine .inr ⟨d,fun _ _ h ↦ inj (congrArg Subtype.val h),?_,?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨j,rfl⟩
        exact tag j
      intro x hx
      obtain ⟨j,hj⟩ := all.symm.subset (show x.val ∈ fiber s i from hx)
      exact ⟨j,Subtype.ext hj⟩
    rintro _ ⟨z,hz,rfl⟩
    exact even z hz
  rw [absent hi]
  exact .inl Set.subsingleton_empty

end GroupOptimization.GeneralDeltaIP.BlockWidth

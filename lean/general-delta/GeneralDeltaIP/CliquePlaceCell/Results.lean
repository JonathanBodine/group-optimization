import GeneralDeltaIP.CliquePlaceCell.Basic

/-! # Placing a cell in the interior, on a spoke, or in the exterior -/

namespace GroupOptimization.GeneralDeltaIP.Clique

theorem placeCell : PlaceCell := by
  intro E M _ _ k m X t f g R Y D I S F j r L vis layout roots root i
  by_cases inside : i ∈ I
  · refine ⟨∅,fun _ ↦ i,i,Set.empty_subset _,fun _ ↦ rfl,
      fun x _ ↦ Placement.empty x,?_,?_⟩
    · intro v hv
      simp [upper,inside] at hv
    intro h eq
    exact ((layout.selected h).1 (eq.symm ▸ inside)).elim
  by_cases selected : i ∈ Set.range j
  · obtain ⟨h,rfl⟩ := selected
    obtain ⟨_,spoke,mem⟩ := layout.selected h
    obtain ⟨x,elem,hubEq,single⟩ := (moveSpoke X t f g R Y vis _ _ spoke).2.2 _ mem
    obtain ⟨J,sub,e,he,small,one,ind⟩ := Placement.pin elem
    refine ⟨J,fun _ ↦ e,e,sub,fun hit ↦ (inside hit).elim,ind,?_,?_⟩
    · intro v hv
      simp [upper] at hv
    intro h' same
    obtain rfl := layout.separate same
    exact ⟨he,x,elem.1,small,one,hubEq,single⟩
  have eq : upper (sees X t f R) I j i = sees X t f R i :=
    ite_eq_right (fun h ↦ h.elim inside selected)
  have hr := root i
  rw [eq] at hr
  obtain ⟨J,sub,slot,ind,links⟩ := Placement.links vis (hr (layout.live i inside))
  refine ⟨J,slot,i,sub,fun hit ↦ (inside hit).elim,ind,?_,
    fun h same ↦ (selected ⟨h,same⟩).elim⟩
  rw [eq]
  exact links

end GroupOptimization.GeneralDeltaIP.Clique

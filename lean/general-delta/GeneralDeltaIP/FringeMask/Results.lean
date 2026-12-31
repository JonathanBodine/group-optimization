import GeneralDeltaChallenges.FringeRim
import GeneralDeltaIP.PatchworkTable.Results

/-! # Masking a display word at a common boundary potential -/

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Binary Relations PotentialTable Subdivision Patchwork
open scoped Classical

theorem mask : Mask := by
  intro E F V H _ _ _ a z T q o M L B N c faith parts rim x u atO atC sol delta pins
  obtain ⟨edges,external⟩ := rim.outer u fun e he ↦ (congrFun delta e).trans (pins e he)
  let w := (q ⁻¹' M).indicator (phys F E x)
  let v := N.indicator u
  have van (t : V) (ht : t ∈ N → u t = u c) : v t = 0 := by
    by_cases h : t ∈ N
    · exact (Set.indicator_of_mem h u).trans ((ht h).trans atC)
    exact Set.indicator_of_notMem h u
  have grounded : v o = 0 := van o (fun _ ↦ atO.trans atC.symm)
  -- Paste the original solution on selected parts and zero on exterior parts.
  have valid : Sum.elim w v ∈ dual T := by
    apply paste T q faith parts
    intro h
    by_cases keep : h ∈ M
    · refine ⟨_,sol,?_,?_⟩
      · rintro e rfl
        exact (Set.indicator_of_mem (show e ∈ q ⁻¹' M from keep) (phys F E x)).symm
      intro t hit
      change u t = v t
      by_cases eq : t = o
      · rw [eq,atO,grounded]
      exact (Set.indicator_of_mem (rim.inner h keep t eq hit) u).symm
    refine ⟨0,(dual T).zero_mem,?_,?_⟩
    · rintro e rfl
      exact (Set.indicator_of_notMem (show e ∉ q ⁻¹' M from keep) (phys F E x)).symm
    intro t hit
    by_cases eq : t = o
    · subst t
      exact grounded.symm
    exact (van t (fun ht ↦ external h keep t ht eq hit)).symm
  refine ⟨_,valid,?_⟩
  funext i
  cases i with
  | inl e =>
    change w e = _
    by_cases h : q e ∈ M
    · rw [Set.indicator_of_mem (show Sum.inl e ∈ roomLabels q M L from .inl ⟨e,h,rfl⟩)]
      exact Set.indicator_of_mem (show e ∈ q ⁻¹' M from h) (phys F E x)
    have out : Sum.inl e ∉ roomLabels q M L := by simp [roomLabels,h]
    rw [Set.indicator_of_notMem out]
    exact Set.indicator_of_notMem (show e ∉ q ⁻¹' M from h) (phys F E x)
  | inr e =>
    change v (z e) - v (a e) = _
    by_cases h : e ∈ L
    · obtain ⟨left,right⟩ := rim.edge e h
      rw [Set.indicator_of_mem (show Sum.inr e ∈ roomLabels q M L from .inr ⟨e,h,rfl⟩),
        show v (z e) = u (z e) from Set.indicator_of_mem right u,
        show v (a e) = u (a e) from Set.indicator_of_mem left u]
      exact congrFun delta e
    have out : Sum.inr e ∉ roomLabels q M L := by simp [roomLabels,h]
    rw [Set.indicator_of_notMem out,van _ (edges e h).1,van _ (edges e h).2,sub_zero]

end GroupOptimization.GeneralDeltaIP.Fringe

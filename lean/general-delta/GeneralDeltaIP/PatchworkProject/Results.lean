import GeneralDeltaChallenges.PatchworkSplit
import GeneralDeltaIP.PatchworkTable.Results
import GeneralDeltaIP.TableRecovery.Results

/-! # Independent projections on disjoint neighborhoods -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Binary Relations PotentialTable Subdivision
open scoped Classical

theorem splitProjections : SplitProjections := by
  intro E I F V H _ _ _ a z T q o N M L faith even parts dn dm home edges i x hx
  obtain ⟨u,zero,sol,difference⟩ := ground T a z o even x hx
  let v := (N i).indicator u
  have full : v ∈ (dual T).map (marks F V) := by
    rw [(faithful_iff_full T).mp faith]
    exact Submodule.mem_top
  obtain ⟨y,hy,read⟩ := full
  -- Keep the original physical word in the selected part, erase the other
  -- designated parts, and use a lift of the new potential everywhere else.
  let w : Bits F := fun e ↦ if q e ∈ M i then x (.inl e) else
    if q e ∈ ⋃ j, M j then 0 else y (.inl e)
  have same (e) (he : q e ∈ M i) : w e = x (.inl e) := by simp [w,he]
  have off (j) (ne : j ≠ i) (e) (he : q e ∈ M j) : w e = 0 := by
    have out := Set.disjoint_left.mp (dm ne) he
    have hit : q e ∈ ⋃ j, M j := Set.mem_iUnion.mpr ⟨j,he⟩
    simp only [w,ite_eq_right out,ite_eq_left hit]
  have grounded : v o = 0 := by simp [v,Set.indicator,zero]
  have valid : Sum.elim w v ∈ dual T := by
    apply paste T q faith parts
    intro h
    by_cases selected : h ∈ M i
    · refine ⟨_,sol,fun e eq ↦ (same e (eq.symm ▸ selected)).symm,?_⟩
      intro t hit
      change u t = v t
      by_cases atO : t = o
      · rw [atO,zero,grounded]
      exact (Set.indicator_of_mem (home.1 i h selected t atO hit) u).symm
    by_cases tagged : h ∈ ⋃ j, M j
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp tagged
      have ne : j ≠ i := by rintro rfl; contradiction
      refine ⟨0,(dual T).zero_mem,fun e eq ↦ (off j ne e (eq.symm ▸ hj)).symm,?_⟩
      intro t hit
      by_cases atO : t = o
      · exact atO.symm ▸ grounded.symm
      exact (Set.indicator_of_notMem
        (Set.disjoint_left.mp (dn ne) (home.1 j h hj t atO hit)) u).symm
    exact ⟨y,hy,fun e eq ↦ by simp only [w,eq,ite_eq_right selected,ite_eq_right tagged],
      fun t _ ↦ congrFun read t⟩
  refine ⟨_,⟨_,valid,rfl⟩,?_⟩
  intro j d hd
  by_cases ne : j = i
  · subst j
    rw [Set.indicator_of_mem hd]
    rcases hd with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact same e he
    obtain ⟨left,right⟩ := edges.1 i e he
    change v (z e) - v (a e) = _
    rw [show v (z e) = u (z e) from Set.indicator_of_mem right u,
      show v (a e) = u (a e) from Set.indicator_of_mem left u]
    exact congrFun difference e
  rcases hd with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · have out : Sum.inl e ∉ labels q M L i := by
      rintro (⟨d,hd,eq⟩|⟨_,_,eq⟩)
      · obtain rfl := Sum.inl.inj eq
        exact Set.disjoint_left.mp (dm ne) he hd
      exact Sum.inr_ne_inl eq
    rw [Set.indicator_of_notMem out]
    exact off j ne e he
  obtain ⟨left,right⟩ := edges.1 j e he
  have out : Sum.inr e ∉ labels q M L i := by
    rintro (⟨_,_,eq⟩|⟨d,hd,eq⟩)
    · exact Sum.inl_ne_inr eq
    obtain rfl := Sum.inr.inj eq
    exact Set.disjoint_left.mp (dn ne) left (edges.1 i d hd).1
  rw [Set.indicator_of_notMem out]
  change v (z e) - v (a e) = 0
  rw [show v (z e) = 0 from Set.indicator_of_notMem (Set.disjoint_left.mp (dn ne) right) u,
    show v (a e) = 0 from Set.indicator_of_notMem (Set.disjoint_left.mp (dn ne) left) u,
    sub_zero]

end GroupOptimization.GeneralDeltaIP.Patchwork

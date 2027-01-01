import GeneralDeltaIP.AstraRegular.Quadratic
import GeneralDeltaIP.RepairMarks.Results
import GeneralDeltaIP.RepairActive.Results
import GeneralDeltaIP.RepairThree.Results
import GeneralDeltaIP.RepairCount.Results

/-! # The active outputs in the long-vector argument -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

open Binary PairRepair Relations Block Module Function
open scoped Classical

variable {I : Type} [Fintype I] {V W : Space I} {O K H D : Set I}
    {u r m : ℕ} {B : Fin 3 → Set I}

/-- Delete the support of one short reading. This lowers output rank strictly. -/
theorem active (W : Space I) (O : Set I) (m r : ℕ)
    (rank : finrank (ZMod 2) (project W O) ≤ r)
    (short : ∀ i ∈ live W ∩ O, ∃ x ∈ W, x i ≠ 0 ∧ size O x ≤ m) :
    (live W ∩ O).ncard ≤ m * r := by
  induction r using Nat.strong_induction_on generalizing O with
  | ind r ih =>
    rcases (live W ∩ O).eq_empty_or_nonempty with emp | ⟨i,hi⟩
    · simp [emp]
    obtain ⟨x,hx,hit,small⟩ := short i hi
    let S := O \ support x
    have lt : finrank (ZMod 2) (center W O) < finrank (ZMod 2) (center W S) := by
      by_contra! le
      have eq : center W O = center W S := Submodule.eq_of_le_of_finrank_le
        (cut_sub le_rfl Set.sdiff_subset) le
      have mem : x ∈ center W S := mem_cut.mpr ⟨hx,fun _ h ↦ by_contra fun ne ↦ h.2 ne⟩
      rw [← eq] at mem
      exact hit ((mem_cut.mp mem).2 i hi.2)
    have rS := (rankRules W S).2.2
    have := (rankRules W O).2.2
    have drop : finrank (ZMod 2) (project W S) < r := by omega
    have next := ih _ drop S le_rfl (by
      rintro j ⟨hj,ho,_⟩
      obtain ⟨y,hy,ny,sy⟩ := short j ⟨hj,ho⟩
      exact ⟨y,hy,ny,(Set.ncard_le_ncard (show support y ∩ S ⊆ support y ∩ O from fun _ h ↦ ⟨h.1,h.2.1⟩)).trans sy⟩)
    have sub : live W ∩ O ⊆ (live W ∩ S) ∪ (support x ∩ O) := by
      rintro j ⟨hj,ho⟩
      by_cases h : j ∈ support x
      · exact .inr ⟨h,ho⟩
      exact .inl ⟨hj,ho,h⟩
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add next small).trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ drop)))

private theorem irregularBound (few : FewPins V O K u H D) (detect : sees V K)
    (valid : lists (center (center V H) D) O B)
    (charts : ∀ i, chart (center (center V H) D) (B i)) :
    (excSet (center V H) D O B).ncard + u ≤ pairs u := by
  let W := center V H
  let Y := center W D
  let F := excSet W D O B
  obtain ⟨Q,inc,bound,read⟩ := (exchange.2 V O K u H D few).2 B valid charts
  let G := W ⊓ Q.comap (restrictCoords (ZMod 2) K)
  have sub : G ≤ V := le_trans inf_le_left (cut_le _ _)
  have image : project G K ≤ Q := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have top := Submodule.finrank_mono image
  rw [(rankRules G K).1.mp (detect.restrict sub)] at top
  have free : onto G F := by
    apply (onUnits _ _).mpr
    rintro d ⟨hd,x,rel,exc⟩
    exact ⟨x,⟨rel.1,(read d hd x rel exc).1⟩,fun j hj ↦ rel.2 j hj.1⟩
  have keep : Y ≤ center G F := by
    intro x hx
    obtain ⟨mem,zero⟩ := mem_cut.mp hx
    exact mem_cut.mpr ⟨⟨mem,inc (mem_project.mpr ⟨x,hx,rfl⟩)⟩,fun d hd ↦ zero d hd.1⟩
  have lo := Submodule.finrank_mono keep
  rw [show finrank (ZMod 2) Y = u from few.valid.2.2.2] at lo
  have eq := (rankRules G F).2.2
  rw [(rankRules G F).2.1.mp free] at eq
  exact (Nat.add_le_add_left lo _).trans (eq.trans_le (top.trans bound))

private theorem outside (few : FewPins V O K u H D) (detect : sees V K)
    (valid : lists (center (center V H) D) O B)
    (charts : ∀ i, chart (center (center V H) D) (B i))
    (short : ∀ i ∈ live (center V H) ∩ O, ∃ x ∈ center V H, x i ≠ 0 ∧ size O x ≤ m) :
    (live (center V H) ∩ (O \ ⋃ i, B i)).ncard ≤ m * pairs u := by
  let W := center V H
  let Y := center W D
  let F := excSet W D O B
  let A := O \ ⋃ i, B i
  let T := center W F
  apply active W A m (pairs u)
  · have sub : project T A ≤ project Y A := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
      obtain ⟨mem,zero⟩ := mem_cut.mp hx
      obtain ⟨y,hy,agree⟩ := clearPins W D O B (freePins V O K u H D few) x mem zero
      exact mem_project.mpr ⟨y,hy,funext fun i ↦ (agree i.val i.property).symm⟩
    have images := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
    rw [show finrank (ZMod 2) Y = u from few.valid.2.2.2] at images
    have kernels := Submodule.finrank_mono (show center T A ≤ center W A from
      cut_sub (cut_le _ _) Set.Subset.rfl)
    have cost : finrank (ZMod 2) W ≤ finrank (ZMod 2) T + F.ncard := sectionRank W F
    rw [← (rankRules W A).2.2,← (rankRules T A).2.2] at cost
    have cnt : F.ncard + u ≤ pairs u := irregularBound few detect valid charts
    omega
  rintro j ⟨hj,ho,_⟩
  obtain ⟨y,hy,ny,sy⟩ := short j ⟨hj,ho⟩
  exact ⟨y,hy,ny,(Set.ncard_le_ncard (show support y ∩ A ⊆ support y ∩ O from fun _ h ↦ ⟨h.1,h.2.1⟩)).trans sy⟩

theorem activeGeneral (few : FewPins V O K u H D) (detect : sees V K)
    (short : ∀ i ∈ live (center V H) ∩ O, ∃ x ∈ center V H, x i ≠ 0 ∧ size O x ≤ m) :
    (live (center V H) ∩ O).ncard ≤ 3*u + m*pairs u := by
  let W := center V H
  let Y := center W D
  obtain ⟨B,valid,charts,small⟩ := threeCharts_of_basis chartOn Y O few.valid.2.2.1
  rw [show finrank (ZMod 2) Y = u from few.valid.2.2.2] at small
  have sub : live W ∩ O ⊆ (⋃ i, B i) ∪ (live W ∩ (O \ ⋃ i, B i)) := by
    intro i hi
    by_cases h : i ∈ ⋃ i, B i
    · exact .inl h
    exact .inr ⟨hi.1,hi.2,h⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add small (outside few detect valid charts short)))

/-- At the first threshold, a one-dimensional pinned witness accounts for all
live outputs. Its weight is even, so the preliminary bound of five drops to four. -/
theorem activeOne {E M : Type} [Fintype E] [Fintype M] {U : Relations.Rel E M}
    {K H D : Set (E ⊕ M)} (few : FewPins U (output E M) K 1 H D) (detect : sees U K)
    (even : EvenMarks U) (short : ∀ i ∈ live (center U H) ∩ output E M,
      ∃ x ∈ center U H, x i ≠ 0 ∧ size (output E M) x ≤ 2) :
    (live (center U H) ∩ output E M).ncard ≤ 4 := by
  let O := output E M
  let W := center U H
  let Y := center W D
  have dim : finrank (ZMod 2) Y = 1 := few.valid.2.2.2
  obtain ⟨B,valid,charts,_⟩ := threeCharts_of_basis chartOn Y O few.valid.2.2.1
  have empty : excSet W D O B = ∅ := by
    have h : (excSet W D O B).ncard + 1 ≤ 1 := irregularBound few detect valid charts
    exact (Set.ncard_eq_zero).mp (by omega)
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show Y ≠ ⊥ by
    intro eq
    rw [eq,finrank_bot] at dim
    omega)
  have span : Submodule.span (ZMod 2) {y} = Y := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
    ((finrank_span_singleton ny).trans dim.symm)
  have eq : live W ∩ O = support y ∩ O := by
    refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨⟨y,cut_le W D hy,hi.1⟩,hi.2⟩)
    rintro i ⟨⟨x,hx,nz⟩,ho⟩
    refine ⟨?_,ho⟩
    have word : ∃ z ∈ Y, z i ≠ 0 := by
      by_cases h : i ∈ ⋃ i, B i
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        obtain ⟨z,hz,read⟩ := (charts j).2 x
        exact ⟨z,hz,fun zero ↦ nz ((read i hj).symm.trans zero)⟩
      obtain ⟨z,hz,read⟩ := clearPins W D O B (freePins _ _ _ _ _ _ few) x hx
        (by rw [empty]; exact fun _ h ↦ h.elim)
      exact ⟨z,hz,fun zero ↦ nz ((read i ⟨ho,h⟩).trans zero)⟩
    obtain ⟨z,hz,hit⟩ := word
    rw [← span] at hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact fun zero ↦ hit (show c • y i = 0 by rw [zero,smul_zero])
  have card : (live W ∩ O).ncard ≤ 5 := activeGeneral few detect short
  have ne : (live W ∩ O).ncard ≠ 5 := by
    intro e
    have h : size (output E M) y = 5 := congrArg Set.ncard eq.symm |>.trans e
    have par : ∑ i, marks E M y i = 0 := even y (cut_le _ _ (cut_le _ _ hy))
    rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,← wt,← size_output,h] at par
    exact (by decide : (5 : ZMod 2) ≠ 0) par
  change (live W ∩ O).ncard ≤ 4
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

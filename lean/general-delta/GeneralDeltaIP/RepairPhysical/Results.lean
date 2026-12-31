import GeneralDeltaChallenges.RepairCopies
import GeneralDeltaIP.RepairColumn.Results
import GeneralDeltaIP.RepairPredict.Results
import GeneralDeltaIP.RepairCommon.Results

/-! # Two physical column bases and a class of rows with sparse physical errors -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Module Function
open scoped Classical

private theorem count_square {I : Type} [Fintype I] {f : I → Bits I} {R A : Set I}
    (sq : Square f R A) : A.ncard = R.ncard :=
  ((rankRules _ _).2.1.mp sq.1.2).symm.trans (((rankRules _ _).1.mp sq.1.1).trans sq.2)

theorem boundPhysTwin_of_rows (sec : RowsSection) : BoundPhysTwin := by
  intro I _ U O D S f p g n idRows lim double R A B twin
  have a := twin.left.trans double.sub
  have b := twin.right.trans double.sub
  have inc := Set.union_subset twin.left twin.right
  obtain ⟨eq,sq⟩ := sec U D f idRows _ (inc.trans double.sub)
  let W := center (rows f (A ∪ B)) R
  let L := center W {p}
  have secL : Section U L := section_cut (section_cut ⟨_,eq⟩ R) {p}
  have seeB : sees L B :=
    (rowsApart_of_sections sec U D f idRows A a B b twin.apart R twin.first).restrict (cut_le W _)
  have seeA : sees L A := by
    have h := rowsApart_of_sections sec U D f idRows B b A a twin.apart.symm R twin.second
    rw [Set.union_comm] at h
    exact h.restrict (cut_le W _)
  have inside : L ≤ parityCut f S p :=
    cut_sub ((cut_le _ R).trans (Submodule.span_mono (Set.image_mono inc))) Set.Subset.rfl
  have seeCopy : sees L (g '' A) := by
    intro x hx zero
    exact seeA x hx fun i hi ↦
      (double.copy x (inside hx) i (twin.left hi)).symm.trans (zero _ ⟨i,hi,rfl⟩)
  have outside : g '' A ⊆ O \ D := by
    rintro _ ⟨i,hi,rfl⟩
    exact double.other i (twin.left hi)
  have dis : Disjoint D (g '' A) := Set.disjoint_left.mpr fun _ hd hm ↦ (outside hm).2 hd
  have good : Three L O := by
    refine ⟨![A,B,g '' A],?_,?_⟩
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
        | exact (ne rfl).elim
        | exact twin.apart
        | exact twin.apart.symm
        | exact dis.mono_left a
        | exact dis.mono_left b
        | exact (dis.mono_left a).symm
        | exact (dis.mono_left b).symm
    intro i
    fin_cases i
    · exact ⟨a.trans double.marked,seeA⟩
    · exact ⟨b.trans double.marked,seeB⟩
    exact ⟨outside.trans Set.sdiff_subset,seeCopy⟩
  have cut : finrank (ZMod 2) (rows f (A ∪ B)) ≤ finrank (ZMod 2) W + R.ncard :=
    sectionRank _ R
  rw [sq.2,Set.ncard_union_eq twin.apart,count_square twin.first,count_square twin.second] at cut
  have last : finrank (ZMod 2) W ≤ finrank (ZMod 2) L + 1 := by
    simpa only [Set.ncard_singleton] using sectionRank W {p}
  have left : R.ncard ≤ finrank (ZMod 2) W := Nat.le_of_add_le_add_right cut
  exact left.trans (last.trans (Nat.add_le_add_right (lim L secL good) _))

/-- Every prediction made from the selected columns is constant on an
agreement class of their readings. -/
private theorem same_prediction {I : Type} {f : I → Bits I} {R T : Set I}
    (same : manyEqual f T R) {x : Bits I} (hx : x ∈ rows (col f) R)
    (i) (hi : i ∈ T) (j) (hj : j ∈ T) : x i = x j := by
  let L := (LinearMap.proj i : Bits I →ₗ[ZMod 2] ZMod 2) - LinearMap.proj j
  have sub : rows (col f) R ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (same i hi j hj e he))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub hx))

theorem physicalClass : PhysicalClass := by
  intro I _ O S f n b limit many
  obtain ⟨R,A,B,twin,predict⟩ := twoPredictions (col f) Oᶜ S
  have small := limit R A B twin
  have enough : 2^R.ncard * b < (S \ (A ∪ B)).ncard := by
    have count := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset twin.left twin.right)
    rw [Set.ncard_union_eq twin.apart,count_square twin.first,count_square twin.second] at count
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) small))
    omega
  obtain ⟨T,sub,big,same⟩ := equalClass f _ _ _ enough
  obtain ⟨j,hj⟩ := (Set.ncard_pos T.toFinite).mp ((Nat.zero_le _).trans_lt big)
  refine ⟨T,sub.trans Set.sdiff_subset,big,?_⟩
  intro e he
  have approx : ∃ y ∈ rows (col f) R, size (S \ (A ∪ B)) (col f e - y) ≤ 1 := by
    by_cases hit : e ∈ R
    · refine ⟨_,Submodule.subset_span ⟨e,hit,rfl⟩,?_⟩
      simp [size]
    obtain ⟨y,mem,h⟩ := predict e ⟨he,hit⟩
    exact ⟨y,mem,h.elim (fun a ↦ a.2) (fun b ↦ b.2)⟩
  obtain ⟨y,mem,cost⟩ := approx
  refine ⟨y j,le_trans (Set.ncard_le_ncard ?_) cost⟩
  rintro i ⟨hi,ne⟩
  exact ⟨sub_ne_zero.mpr (fun eq ↦ ne (eq.trans (same_prediction same mem i hi j hj))),sub hi⟩

end GroupOptimization.GeneralDeltaIP.PairRepair

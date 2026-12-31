import GeneralDeltaChallenges.BorderWidth
import GeneralDeltaIP.LinearWidth.Order
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results

/-! # Zero padding and restoration of border labels -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Binary Module Relations Block PairRepair
open scoped Classical

variable {I : Type} [Fintype I]

/-- On every shore the discarded labels contribute no rank. -/
private theorem shore (U : Space I) (S X : Set I) (off : ∀ x ∈ U, zeroOn Sᶜ x) :
    finrank (ZMod 2) (project U X) ≤
      finrank (ZMod 2) (project (project U S) (Subtype.val ⁻¹' X)) := by
  let T : Set S := Subtype.val ⁻¹' X
  let pad : Bits T →ₗ[ZMod 2] Bits X := LinearMap.pi fun i ↦
    if hi : i.val ∈ S then LinearMap.proj (⟨⟨i.val,hi⟩,i.property⟩ : T) else 0
  have sub : project U X ≤ (project (project U S) T).map pad := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    funext i
    by_cases hi : i.val ∈ S
    · simp [pad,hi]
    simp [pad,hi,off x hx i hi]
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)

private theorem cut (U : Space I) (S X : Set I) (off : ∀ x ∈ U, zeroOn Sᶜ x) :
    cutOrder U X ≤ cutOrder (project U S) (Subtype.val ⁻¹' X) := by
  rw [cutOrder,cutOrder,← Set.preimage_compl]
  exact (Nat.sub_le_sub_right (Nat.add_le_add (shore U S X off) (shore U S Xᶜ off)) _).trans
    (Nat.sub_le_sub_left (finrank_project_le U S) _)

theorem padZero : PadZero := by
  intro I _ U A zero
  let S := Aᶜ
  have off : ∀ x ∈ U, zeroOn Sᶜ x := by simpa [S]
  obtain ⟨e,low⟩ := linearAtMost_linearWidth (project U S)
  let decomp := Equiv.Set.sumCompl S
  let f := decomp.symm.trans ((Equiv.sumCongr e (Fintype.equivFin ↥(Sᶜ))).trans finSumFinEquiv)
  have agree (i : S) : (f i.val).val = (e i).val := by
    change (f (decomp (Sum.inl i))).val = _
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  obtain ⟨g,order⟩ := exists_prefix_order f f.injective
  refine (linearWidth_le_iff U).mpr ⟨g,fun k ↦ ?_⟩
  obtain ⟨l,hl⟩ := order k
  have eq : (Subtype.val : S → I) ⁻¹' {i | (g i).val < k} = {i | (e i).val < l} := by
    ext i
    change (g i.val).val < k ↔ (e i).val < l
    rw [hl,agree]
  apply (cut U S _ off).trans
  rw [eq]
  exact low l

theorem restoreWidth : RestoreWidth := by
  intro I _ U A B sub
  let W := keep (center U B) Aᶜ
  have zero : ∀ x ∈ W, zeroOn A x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Wing.mem_keep_iff.mp hx
    exact fun i hi ↦ Set.indicator_of_notMem (show i ∉ Aᶜ from fun out ↦ out hi) _
  have common : center U A ≤ U ⊓ W := by
    intro x hx
    refine ⟨cut_le _ _ hx,Wing.mem_keep_iff.mpr ⟨x,cut_sub le_rfl sub hx,?_⟩⟩
    funext i
    by_cases hi : i ∈ Aᶜ
    · exact Set.indicator_of_mem hi x
    exact (Set.indicator_of_notMem hi x).trans ((mem_cut.mp hx).2 i (by simpa using hi)).symm
  have rank : finrank (ZMod 2) W ≤ finrank (ZMod 2) U := by
    rw [show W = cutSum Aᶜ (project (center U B) Aᶜ) ⊥ from rfl,finrank_cutSum,
      finrank_bot,add_zero]
    exact (finrank_project_le _ _).trans (Submodule.finrank_mono (cut_le _ _))
  have small : distance U W ≤ A.ncard := by
    rw [distance,max_eq_left rank,Nat.sub_le_iff_le_add,add_comm A.ncard]
    exact (sectionRank U A).trans (Nat.add_le_add_right (Submodule.finrank_mono common) _)
  have width := padZero W A zero
  rw [show project W Aᶜ = project (center U B) Aᶜ from
    Wing.Cost.keep_project _ Set.Subset.rfl] at width
  obtain ⟨e,low⟩ := linearAtMost_linearWidth W
  refine (linearWidth_le_iff U).mpr ⟨e,fun k ↦ ?_⟩
  exact (cutOrder_le_add_two_mul_distance U W _).trans
    (Nat.add_le_add ((low k).trans width) (Nat.mul_le_mul_left _ small))

end GroupOptimization.GeneralDeltaIP.Border

import TrimodularIP.Linkage.Faces
import TrimodularIP.Sites.Realize

/-! # Independent optimal prices on each nonnegative site fiber -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {b α : ι → ℝ}

def SiteBasis (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (b : ι → ℝ) :=
  IndependentPositions ((kernel D I).map (realMat D).mulVecLin) (support b)

theorem fiberPrices (hf : Free D I P) (hx : 0 ≤ realMat D *ᵥ x) :
    ∃ y b, y - x ∈ kernel D I ∧ 0 ≤ realMat D *ᵥ y ∧ 0 ≤ b ∧
      SiteBasis D I b ∧ (∀ z ∈ kernel D I, b ⬝ᵥ (realMat D *ᵥ z) = P z) ∧
      b ⬝ᵥ (realMat D *ᵥ y) = 0 := by
  let V := kernel D I
  let R := (realMat D).mulVecLin.comp V.subtype
  let f := P.comp V.subtype
  have hb (w : V) (hw : R w ≤ 0) : f w ≤ 0 := by
    suffices h : -w.val ∈ fiber D I ∅ by
      simpa [f] using hf _ h
    refine ⟨by rw [mulVec_neg,neg_nonneg]; exact hw,fun i hi ↦ ?_⟩
    rw [mulVec_neg,Pi.neg_apply,mem_kernel.mp w.property i hi]
    simp [bit]
  obtain ⟨_,a,_,ha,he,_,_⟩ := finiteLPDuality R 0 f ⟨0,by simp⟩ ⟨0,hb⟩
  let u := realMat D *ᵥ x
  have hub (w : V) (hw : R w ≤ u) : f w ≤ a ⬝ᵥ u := by
    rw [← he]
    exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hw i) (ha i))
  obtain ⟨z,r,hz,hr,her,ho,_⟩ := finiteLPDuality R u f ⟨0,by rw [map_zero];exact hx⟩
    ⟨_,hub⟩
  let W := V.map (realMat D).mulVecLin
  obtain ⟨b,hbr,hbe,hcost,hbi⟩ := reduceSupport W r u hx
  have hbn : 0 ≤ b := by
    intro i
    rcases (hr i).eq_or_lt with hi|hi
    · exact ((hbr i).1 hi.symm).ge
    exact nonneg_of_mul_nonneg_left (hbr i).2 hi
  have heq (w : V) : b ⬝ᵥ R w = f w := (hbe _ ⟨w.val,w.property,rfl⟩).trans (her w)
  have hnon : 0 ≤ realMat D *ᵥ (x - z.val) := by
    rw [mulVec_sub,sub_nonneg]
    exact hz
  refine ⟨x - z.val,b,by simp,hnon,hbn,hbi,
    fun w hw ↦ heq ⟨w,hw⟩,le_antisymm ?_ ?_⟩
  · rw [mulVec_sub,dotProduct_sub,sub_nonpos]
    change b ⬝ᵥ u ≤ b ⬝ᵥ R z
    rw [heq,ho]
    simpa [cost,abs_of_nonneg (hbn _),abs_of_nonneg (hr _),dotProduct] using hcost
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hbn i) (hnon i)

theorem SiteBasis.union (h : LocalData D F γ I) (hb : SiteBasis D I b) :
    IndependentPositions (columns D) ((I : Set ι) ∪ support b) := by
  intro w hw he
  have hzero : hide I w = 0 := by
    apply hb
    · intro i hi
      by_cases hi' : i ∈ I
      · exact (hi (by simp [hi'])).elim
      exact (hw (show w i ≠ 0 by simpa [hi'] using hi)).resolve_left hi'
    rintro _ ⟨v,hv,rfl⟩
    change hide I w ⬝ᵥ (realMat D *ᵥ v) = _
    rw [← he _ (show realMat D *ᵥ v ∈ columns D from ⟨v,rfl⟩)]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · simp [hi,mem_kernel.mp hv _ hi]
    simp [hi]
  have hoff (i) (hi : i ∉ I) : w i = 0 := by simpa [hi] using congrFun hzero i
  ext i
  by_cases hi : i ∈ I
  · have hval := he _ (show realMat D *ᵥ realVec (Projection.lift h ⟨i,hi⟩) ∈ columns D from ⟨_,rfl⟩)
    rw [dotProduct,sum_eq_single i] at hval
    · simpa [(unit_eval h ⟨i,hi⟩).2 i hi] using hval
    · intro j _ hji
      by_cases hj : j ∈ I
      · simp [(unit_eval h ⟨i,hi⟩).2 j hj,hji]
      simp [hoff _ hj]
    simp
  exact hoff _ hi

theorem SiteBasis.disjoint (hb : SiteBasis D I b) (hi : i ∈ I) : b i = 0 := by
  by_contra hn
  obtain ⟨_,⟨v,hv,rfl⟩,hne,_⟩ := IndependentPositions.isolate hb (i := i) hn
  exact hne (mem_kernel.mp hv _ hi)

theorem SiteBasis.isolate (h : LocalData D F γ I) (hb : SiteBasis D I b) (hi : i ∈ I) :
    ∃ r, Circuit (columns D) (D *ᵥ r) ∧
      (∀ j ∈ I, (D *ᵥ r) j = if j = i then 1 else 0) ∧ b ⬝ᵥ (realMat D *ᵥ realVec r) = 0 := by
  have hv := UnitSpace.of_columns h.rows.tu
  obtain ⟨q,hq,hqi,hoff⟩ := (hb.union h).circuit hv.stable (show i ∈ _ from .inl hi)
  have bound := abs_le.mp (hv.unit _ hq i)
  have ex : ∃ g, Circuit (columns D) g ∧ g i = 1 ∧
      ∀ j ∈ (I : Set ι) ∪ support b, j ≠ i → g j = 0 := by
    rcases (show q i = 1 ∨ q i = -1 by omega) with hi|hi
    · exact ⟨q,hq,hi,hoff⟩
    exact ⟨-q,hq.neg,by simp [hi],fun j hj hne ↦ by simp [hoff j hj hne]⟩
  obtain ⟨g,hg,hgi,hg'⟩ := ex
  obtain ⟨r,rfl⟩ := h.rows.rounding.lift hg.elementary.mem
  refine ⟨r,hg,fun j hj ↦ ?_,?_⟩
  · split
    · next h => rw [h,hgi]
    · next h => exact hg' j (.inl hj) h
  rw [← realVec_mulVec]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases hj : b j = 0
  · rw [hj,zero_mul]
  have hne : j ≠ i := by rintro rfl; exact hj (hb.disjoint hi)
  simp [hg' j (.inr hj) hne]

end GroupOptimization.TrimodularIP.Linkage

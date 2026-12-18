import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP
open Circuits (columns realMat)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}

def frameAt (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (i : Fin k) :
    Mat ℤ n (p + i.val) :=
  (Certificates.stack T (Matrix.of fun j : Fin i.val ↦ (w (j.castLE i.isLt.le)).w))ᵀ

theorem independent (h : Retained T w D) (i : Fin k) :
    LinearIndependent ℚ (overQ (frameAt T w i)).col := by
  let a : Fin p ⊕ Fin i.val → Fin p ⊕ Fin k := Sum.map id (Fin.castLE i.isLt.le)
  have hi : Function.Injective a := Sum.map_injective.mpr ⟨Function.injective_id,
    Fin.castLE_injective i.isLt.le⟩
  have he : (overQ (frameAt T w i)).col =
      (overQ (H T w k le_rfl)).row ∘ (a ∘ finSumFinEquiv.symm) := by
    funext j l
    cases j using Fin.addCases with
    | left j => simp [frameAt,overQ,a,H]
    | right j => simp [frameAt,overQ,a,H]
  rw [he]
  exact h.2.2.2.comp _ (hi.comp finSumFinEquiv.symm.injective)

theorem fullAt (h : Retained T w D) (i : Fin k) : Full (frameAt T w i) :=
  (Distance.integer_independent ℚ _).mp (independent h i)

theorem rankAt (h : Retained T w D) (i : Fin k) :
    (overQ (frameAt T w i)).rank = p + i.val :=
  (Distance.columns_rank _).symm.trans (fullAt h i).dim

def pivot (h : Retained T w D) (i : Fin k) :=
  Greedy.order (overQ (frameAt T w i)) ∅ (rankAt h i)

theorem pivot_ne (h : Retained T w D) (i : Fin k) :
    orderedDet (frameAt T w i) (pivot h i) ≠ 0 := by
  have hq : LinearIndependent ℚ (overQ ((frameAt T w i).submatrix (pivot h i) id)).row :=
    (Greedy.order_spec _ _ (rankAt h i)).2
  have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hq))
  exact fun hz ↦ hd ((Int.cast_det _).symm.trans (by rw [← orderedDet,hz,Int.cast_zero]))

theorem frame_le (i : Fin k) :
    columns (frameAt T w i) ≤ U ↔
    (∀ l, realVec (T l) ∈ U) ∧ (∀ j, j < i → realVec (w j).w ∈ U) := by
  rw [columns,range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  have lft (l : Fin p) :
      (realMat (frameAt T w i)).col (l.castAdd i.val) = realVec (T l) := by
    funext j
    change ((Certificates.stack T (Matrix.of fun j : Fin i.val ↦ (w (j.castLE i.isLt.le)).w) (l.castAdd i.val) j : ℤ) : ℝ) = _
    rw [Certificates.stack_left]; rfl
  have rgt (j : Fin i.val) :
      (realMat (frameAt T w i)).col (j.natAdd p) = realVec (w (j.castLE i.isLt.le)).w := by
    funext l
    change ((Certificates.stack T (Matrix.of fun j : Fin i.val ↦ (w (j.castLE i.isLt.le)).w) (j.natAdd p) l : ℤ) : ℝ) = _
    rw [Certificates.stack_right]; rfl
  constructor
  · intro h
    constructor
    · intro l
      simpa only [lft,rgt] using! h (l.castAdd i.val)
    intro j hj
    simpa only [lft,rgt] using! h ((⟨j.val,hj⟩ : Fin i.val).natAdd p)
  rintro ⟨ht,hw⟩ l
  cases l using Fin.addCases with
  | left l => simpa only [lft,rgt] using! ht l
  | right j => simpa only [lft,rgt] using! hw (j.castLE i.isLt.le) j.isLt

theorem prefix_le (j : ℕ) (hj : j ≤ k) :
    columns (H T w j hj)ᵀ ≤ U ↔
    (∀ l, realVec (T l) ∈ U) ∧ (∀ i : Fin k, i.val < j → realVec (w i).w ∈ U) := by
  rw [columns,range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  constructor
  · intro h
    exact ⟨fun l ↦ h (.inl l),fun i hi ↦ h (.inr ⟨i.val,hi⟩)⟩
  rintro ⟨ht,hw⟩ (l|i)
  · exact ht l
  exact hw (i.castLE hj) i.isLt

theorem frame_eq (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (i : Fin k) :
    columns (frameAt T w i) = columns (H T w i.val i.isLt.le)ᵀ := by
  apply le_antisymm
  · rw [frame_le]
    exact (prefix_le _ _).mp le_rfl
  rw [prefix_le]
  exact (frame_le _).mp le_rfl

theorem next_le (i : Fin k) :
    columns (H T w (i.val + 1) i.isLt)ᵀ ≤ U ↔
    columns (frameAt T w i) ≤ U ∧ realVec (w i).w ∈ U := by
  rw [prefix_le,frame_le]
  constructor
  · rintro ⟨ht,hw⟩
    exact ⟨⟨ht,fun j hj ↦ hw j (Nat.lt_succ_of_lt hj)⟩,hw i (Nat.lt_succ_self _)⟩
  rintro ⟨⟨ht,hw⟩,hi⟩
  refine ⟨ht,fun j hj ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
  · exact hw j h
  rw [Fin.ext h]
  exact hi

theorem prepend_le {A : Mat ℤ n r} {v : Vec ℤ n} :
    columns (prepend A v) ≤ U ↔ columns A ≤ U ∧ realVec v ∈ U := by
  simp only [columns,range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  constructor
  · exact fun h ↦ ⟨fun j ↦ h j.succ,h 0⟩
  rintro ⟨h,hv⟩ i
  cases i using Fin.cases with
  | zero => exact hv
  | succ j => exact h j

theorem next_eq (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (i : Fin k) :
    columns (prepend (frameAt T w i) (w i).w) = columns (H T w (i.val+1) i.isLt)ᵀ := by
  apply le_antisymm
  · rw [prepend_le]
    exact (next_le i).mp le_rfl
  rw [next_le]
  exact prepend_le.mp le_rfl

end GroupOptimization.GroupConstrainedIP.RowBound

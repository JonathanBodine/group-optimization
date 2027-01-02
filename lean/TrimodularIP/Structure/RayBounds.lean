import TrimodularChallenges.Gains
import TrimodularIP.Rounding.Rays
import GroupOptimization.TU.Basic

/-!
# Matrix and ray estimates for Theorem 1.3

Paper II's adapted row basis singles out a nonzero entry of a circuit.
Replacing that row by a loose row gives its evaluation by a determinant.
No general-position assumption or distinctness of the original rows is used.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ}

theorem MassRows.rounding (h : MassRows D F γ) : RoundingRows D F γ :=
  ⟨h.identityRows,fun f ↦ h.minors n f id,h.residue⟩

theorem MassRows.tu (h : MassRows D F γ) : D.IsTotallyUnimodular := by
  intro s I J _ _
  apply (Polyhedra.sign_iff_abs_le _).mpr
  have b := h.minors s (Sum.inl ∘ I) J
  change |((realMat D).submatrix I J).det| ≤ 1 at b
  have eq : (((D.submatrix I J).det : ℤ) : ℝ) = ((realMat D).submatrix I J).det :=
    Int.cast_det _
  rw [← eq] at b
  exact_mod_cast b

theorem RoundingRows.full (h : RoundingRows D F γ) : Full D :=
  mulVec_injective_iff.mp h.injective

/-- Replacing a pivot row by a test row. The scale of the determinant
is retained, so the same identity also works outside the TU case. -/
theorem det_replace_single {B : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnit B.det)
    {j : Fin n} {q : Fin n → ℝ} (hq : B *ᵥ q = Pi.single j 1) (w : Fin n → ℝ) :
    (B.updateRow j w).det = B.det * (w ⬝ᵥ q) := by
  have he : B.adjugate.col j = B.det • q := by
    apply Matrix.mulVec_injective_of_det_ne_zero hu.ne_zero
    rw [mulVec_smul,hq]
    ext i
    change (B * B.adjugate) i j = _
    rw [mul_adjugate, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply]
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  change B.adjugate.col j ⬝ᵥ w = _
  rw [he, smul_dotProduct, dotProduct_comm q w, smul_eq_mul]

variable [Fintype ι]

/-- Every loose row evaluates in [−1,1] on a primitive ray. -/
theorem MassRows.loose_le (h : MassRows D F γ) (hr : PositionRay D r) (i : κ) :
    |(F *ᵥ realVec r) i| ≤ 1 := by
  obtain ⟨p,hp⟩ := exists_coord hr.1.elementary.ne
  obtain ⟨f,j,hf,hj,hzero⟩ := adapted h.rounding.full hr.1.elementary hp
  let B := (realMat D).submatrix f id
  have deteq : (orderedDet D f : ℝ) = B.det := cast_orderedDet D f
  have hb : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [← deteq]; exact_mod_cast hf)
  have h1 : 1 ≤ |B.det| := by
    rw [← deteq]
    have hi : 1 ≤ |orderedDet D f| := Int.add_one_le_of_lt (abs_pos.mpr hf)
    exact_mod_cast hi
  have q : B *ᵥ realVec r = Pi.single j 1 := by
    ext k
    change (realMat D *ᵥ realVec r) (f k) = _
    rw [← realVec_mulVec, Pi.single_apply]
    by_cases hk : k = j
    · rw [ite_eq_left hk,hk,hj]
      rcases hr.binary h.tu p with he|he
      · exact (hp (by simp [he])).elim
      simp [he]
    · rw [ite_eq_right hk]; exact hzero k hk
  let I : Fin n → ι ⊕ κ := update (Sum.inl ∘ f) j (.inr i)
  have eq : (stacked D F).submatrix I id = B.updateRow j (F i) := by
    ext a b
    by_cases ha : a = j <;> simp [I,B,stacked,ha]
  have minor := h.minors n I id
  rw [eq,det_replace_single hb q,abs_mul] at minor
  exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans minor

omit [Fintype ι] in
theorem MassRows.gain_eq (h : MassRows D F γ) (r : Fin n → ℤ) (i : κ) :
    ∃ t : ℤ, gain F i (realVec r) = ((γ ⬝ᵥ r + 3 * t : ℤ) : ℝ) := by
  choose a ha using h.residue i
  refine ⟨a ⬝ᵥ r, ?_⟩
  simp only [gain, mulVec, dotProduct, realVec_apply, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc, ha]
  ring

/-- A ray of residue two automatically satisfies both sides of the slab. -/
theorem MassRows.target_in_box (h : MassRows D F γ) (hr : PositionRay D r)
    (ht : TargetResidue γ r) : InQ3 D F (realVec r) := by
  constructor
  · intro i
    rw [← realVec_mulVec]
    rcases hr.binary h.tu i with he|he <;> simp [he]
  intro i
  obtain ⟨t,he⟩ := h.gain_eq r i
  have hb := abs_le.mp (h.loose_le hr i)
  unfold gain at he
  have lo : (-3 : ℤ) ≤ γ ⬝ᵥ r + 3 * t := by
    exact_mod_cast (show (-3 : ℝ) ≤ ((γ ⬝ᵥ r + 3 * t : ℤ) : ℝ) by linarith)
  have hi : γ ⬝ᵥ r + 3 * t ≤ (3 : ℤ) := by
    exact_mod_cast (show ((γ ⬝ᵥ r + 3 * t : ℤ) : ℝ) ≤ 3 by linarith)
  unfold TargetResidue at ht
  have h' : γ ⬝ᵥ r + 3 * t = -1 ∨ γ ⬝ᵥ r + 3 * t = 2 := by omega
  rcases h' with h'|h' <;> rw [h'] at he <;> norm_num at he <;> constructor <;> linarith

end GroupOptimization.TrimodularIP

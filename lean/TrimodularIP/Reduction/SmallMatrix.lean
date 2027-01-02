import TrimodularIP.Reduction.PrimeBasis
import TrimodularIP.Structure.Minors

/-!
# Proposition 2.3, Step 1 · Reducing the entries

Only maximal minors are bounded before the transformation. These statements
give the mathematical transformation and its inverse. The machine bounds
are a separate obligation.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Function Circuits PrimeBasis
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {p : ℤ}
  {A : Matrix ι (Fin n) ℤ} {B U : Matrix (Fin n) (Fin n) ℤ}

theorem realMat_product [Fintype κ] (M : Matrix ι κ ℤ) (N : Matrix κ τ ℤ) :
    realMat (M * N) = realMat M * realMat N := by
  ext i j
  simp [realMat,Matrix.mul_apply]

theorem realMat_det (B : Matrix (Fin n) (Fin n) ℤ) :
    (realMat B).det = (B.det : ℝ) := (Int.cast_det B).symm

theorem det_unit_abs (hu : IsUnit U.det) : |(realMat U).det| = 1 := by
  rw [realMat_det]
  rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]

theorem inverse_minor_bound (h : FullMinorBound (realMat A) 3)
    (hs : SignedRows (realMat A) (realMat B)) (hb : B.det ≠ 0) :
    SquareMinorBound (realMat A * (realMat B)⁻¹) (3 / |(B.det : ℝ)|) := by
  have hn : (realMat B).det ≠ 0 := by rw [realMat_det]; exact_mod_cast hb
  rw [← realMat_det]
  apply h.tableau (by norm_num) hn hs
  rw [nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hn)]
  exact SignedRows.refl _

theorem small_entry (h : FullMinorBound (realMat A) 3)
    (hs : SignedRows (realMat A) (realMat B)) (hd : |B.det| = p) (hp : 0 < p)
    {i : Fin n} {a : Fin n → ℤ} (hai : a i = 1) (ha : ∀ j, 0 ≤ a j ∧ a j < p)
    (hu : B * U = W p a i) (r : ι) (j : Fin n) :
    |(A * U) r j| ≤ 3 := by
  have hn := abs_pos.mp (hd.trans_gt hp)
  have hB : IsUnit (realMat B).det := isUnit_iff_ne_zero.mpr (by
    rw [realMat_det]; exact_mod_cast hn)
  let S := realMat A * (realMat B)⁻¹
  have hcast : |(B.det : ℝ)| = (p : ℝ) := by exact_mod_cast hd
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have bound (k : Fin n) : |S r k| ≤ 3 / (p : ℝ) := by
    rw [← hcast]
    exact (inverse_minor_bound h hs hn).entry r k
  have he : realVec ((A * U).col j) = S *ᵥ realVec ((W p a i).col j) := by
    rw [← hu, ← mulVec_single_one, ← mulVec_single_one,realVec_mulVec,realVec_mulVec,
      realMat_product,realMat_product,mulVec_mulVec]
    unfold S
    rw [← Matrix.mul_assoc,nonsing_inv_mul_cancel_right _ _ hB]
  have col : (W p a i).col j =
      Pi.single j 1 + Pi.single i (p * (Pi.single j 1 : Fin n → ℤ) i - a j) := by
    rw [← mulVec_single_one,PrimeBasis.action,dotProduct_single,mul_one]
  have val : ((A * U) r j : ℝ) =
      S r j + S r i * (p * (Pi.single j 1 : Fin n → ℤ) i - a j : ℤ) := by
    rw [col] at he
    have hvec (x y : Fin n → ℤ) : realVec (x + y) = realVec x + realVec y := by ext; simp
    have hsingle (k : Fin n) (b : ℤ) :
        realVec (Pi.single k b) = Pi.single k (b : ℝ) := by
      ext l
      simp [Pi.single_apply]
    rw [hvec,hsingle,hsingle,mulVec_add] at he
    simpa [mulVec,dotProduct_single] using congrFun he r
  suffices hx : |((A * U) r j : ℝ)| ≤ 3 by exact_mod_cast hx
  rw [val]
  by_cases hj : i = j
  · subst j
    rw [Pi.single_eq_same,hai,mul_one,Int.cast_sub,Int.cast_one,
      show S r i + S r i * ((p : ℝ) - 1) = S r i * p by ring,
      abs_mul,abs_of_pos hp']
    exact (le_div_iff₀ hp').mp (bound i)
  rw [Pi.single_eq_of_ne hj,mul_zero,zero_sub,Int.cast_neg]
  have hnonneg : 0 ≤ (a j : ℝ) := by exact_mod_cast (ha j).1
  have hle : (a j : ℝ) ≤ p - (1 : ℝ) := by
    exact_mod_cast (show a j ≤ p - 1 by have := ha j; omega)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hnonneg]
  calc
    _ ≤ (3 : ℝ) / p + (3 / p) * (p - 1) :=
      add_le_add (bound j) (mul_le_mul (bound i) hle hnonneg (by positivity))
    _ = 3 := by field_simp; ring

theorem unimodular_preserves (A : Matrix ι (Fin n) ℤ) (h : IsUnit U.det) (f : Fin n → ι) :
    |orderedDet (A * U) f| = |orderedDet A f| := by
  have he : (A * U).submatrix f id = A.submatrix f id * U := by
    rw [submatrix_mul A U f id id bijective_id]
    rfl
  unfold orderedDet
  rw [he,det_mul,abs_mul]
  rcases Int.isUnit_iff.mp h with e|e <;> simp [e]

/-- The square block retained in Step 2 to bound the difference of
two translated feasible solutions. -/
def Short.HasBlock (M : Matrix ι (Fin n) ℤ) : Prop :=
  ∃ f : Fin n → ι, M.submatrix f id = 1 ∨
    ∃ (p : ℤ) (a : Fin n → ℤ) (i : Fin n),
      (p = 2 ∨ p = 3) ∧ a i = 1 ∧ (∀ j, 0 ≤ a j ∧ a j < p) ∧
        M.submatrix f id = W p a i

theorem reduceEntriesWithBlock [Fintype ι] (h : FullMinorBound (realMat A) 3) (hf : Full A) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ Full (A * U) ∧
      (∀ f, |orderedDet (A * U) f| = |orderedDet A f|) ∧
      (∀ r j, |(A * U) r j| ≤ 3) ∧ Short.HasBlock (A * U) := by
  obtain ⟨f,hf⟩ := full_iff.mp hf
  let B := A.submatrix f id
  have hB : B.det ≠ 0 := hf
  have hs : SignedRows (realMat A) (realMat B) :=
    fun i ↦ ⟨f i,1,abs_one,fun j ↦ (one_mul _).symm⟩
  have hp : 0 < |B.det| := abs_pos.mpr hB
  have hm : |B.det| ≤ 3 := by
    have b := h f
    rw [← cast_orderedDet] at b
    exact_mod_cast b
  have block (U : Matrix (Fin n) (Fin n) ℤ) : (A * U).submatrix f id = B * U := by
    rw [submatrix_mul A U f id id bijective_id]
    rfl
  suffices aux : ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
      (∀ r j, |(A * U) r j| ≤ 3) ∧ Short.HasBlock (A * U) by
    obtain ⟨U,hU,hu⟩ := aux
    refine ⟨U,hU,full_iff.mpr ⟨f,?_⟩,unimodular_preserves A hU,hu⟩
    exact abs_pos.mp ((unimodular_preserves A hU f).trans_gt (abs_pos.mpr hf))
  by_cases hone : |B.det| = 1
  · have hu : IsUnit B.det := Int.isUnit_iff.mpr ((abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hone)
    have hu' : IsUnit B⁻¹.det := isUnit_of_mul_isUnit_left (show IsUnit (B⁻¹.det * B.det) by
      rw [← det_mul,nonsing_inv_mul _ hu,det_one]; exact isUnit_one)
    refine ⟨B⁻¹,hu',fun r j ↦ ?_,f,Or.inl ((block _).trans (mul_nonsing_inv _ hu))⟩
    have hb : |(realMat B).det| = 1 := det_unit_abs hu
    have b : SquareMinorBound (realMat (A * B⁻¹)) 3 := by
      have hh : SignedRows (realMat A) (realMat (A * B⁻¹) * realMat B) := by
        rw [← realMat_product,Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.mul_one]
        exact SignedRows.refl _
      simpa [hb] using h.tableau (by norm_num) (abs_pos.mp (by rw [hb]; norm_num)) hs hh
    have he : |((A * B⁻¹) r j : ℝ)| ≤ 3 := b.entry r j
    exact_mod_cast he
  obtain ⟨U,a,i,hu,he,hi,hb⟩ := small_basis (B := B) (p := |B.det|) (by omega) rfl
  exact ⟨U,hu,small_entry h hs rfl hp hi hb he,f,
    Or.inr ⟨_,a,i,by omega,hi,hb,(block _).trans he⟩⟩

/-- The algebraic change of variables in Step 1. It also works for n = 0. -/
theorem reduceEntries [Fintype ι] (h : FullMinorBound (realMat A) 3) (hf : Full A) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ Full (A * U) ∧
      (∀ f, |orderedDet (A * U) f| = |orderedDet A f|) ∧
      ∀ r j, |(A * U) r j| ≤ 3 := by
  obtain ⟨U,hU,hf',hd,hu,_⟩ := reduceEntriesWithBlock h hf
  exact ⟨U,hU,hf',hd,hu⟩

end GroupOptimization.TrimodularIP

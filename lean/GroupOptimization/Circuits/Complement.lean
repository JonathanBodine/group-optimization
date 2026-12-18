import GroupOptimization.Circuits.Height

/-!
# A cross-product identity for complementary minors

Complete A by the coordinate columns indexed by J, and complete B
on the left by the coordinate columns indexed by I'. If AᵀB = 0,
the product of the first transpose with the second completion is
block triangular. Taking determinants gives

    |A_I| |B_J'| = |A_I'| |B_J|

whenever (I,J) and (I',J') partition the row labels. This includes
singular complementary minors and avoids choosing an invertible block.
-/

namespace GroupOptimization.Circuits

open Matrix Function

variable {ι κ : Type} {r s : ℕ}

abbrev Split (ι : Type) (r s : ℕ) := (Fin r ⊕ Fin s) ≃ ι

def left (e : Split ι r s) : Fin r → ι := e ∘ Sum.inl
def right (e : Split ι r s) : Fin s → ι := e ∘ Sum.inr

theorem extend_left [Fintype ι] (h : r + s = Fintype.card ι) {f : Fin r → ι}
    (hf : Injective f) : ∃ e : Split ι r s, left e = f := by
  classical
  let a := Equiv.ofInjective f hf
  have hc : Fintype.card (Fin s) = Fintype.card ((Set.range f)ᶜ : Set ι) := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr a, Fintype.card_fin,
      Fintype.card_fin]
    omega
  let b := Fintype.equivOfCardEq hc
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.Set.sumCompl (Set.range f)), rfl⟩

theorem extend_right [Fintype ι] (h : r + s = Fintype.card ι) {g : Fin s → ι}
    (hg : Injective g) : ∃ e : Split ι r s, right e = g := by
  obtain ⟨e, he⟩ := extend_left (Nat.add_comm s r |>.trans h) hg
  exact ⟨(Equiv.sumComm _ _).trans e, he⟩

/-- A separate row order can be used in each factor. -/
theorem det_pair [Fintype ι] [Fintype κ] [DecidableEq κ] (M N : Matrix ι κ ℤ)
    (e f : κ ≃ ι) :
    (M.submatrix e id).det.natAbs * (N.submatrix f id).det.natAbs =
      (Mᵀ * N).det.natAbs := by
  let σ := e.trans f.symm
  have hperm : (N.submatrix e id).det.natAbs = (N.submatrix f id).det.natAbs := by
    have he : N.submatrix e id = (N.submatrix f id).submatrix σ id := by
      ext i j
      simp [σ]
    rw [he, det_permute, Int.natAbs_mul, Int.cast_id, Int.natAbs_of_isUnit
      (Equiv.Perm.sign σ).isUnit, one_mul]
  have hp : Mᵀ * N = (M.submatrix e id)ᵀ * N.submatrix e id := by
    rw [transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, submatrix_id_id]
  rw [hp, det_mul, det_transpose, Int.natAbs_mul, hperm]

section Coordinate

variable [DecidableEq ι]

def coord (f : κ → ι) : Matrix ι κ ℤ := (1 : Matrix ι ι ℤ).submatrix id f

theorem coord_left [Fintype ι] (f : κ → ι) (B : Matrix ι (Fin s) ℤ) :
    (coord f)ᵀ * B = B.submatrix f id := by
  rw [coord, transpose_submatrix, transpose_one]
  exact ((submatrix_mul (1 : Matrix ι ι ℤ) B f id id Function.bijective_id).symm.trans
    (by rw [Matrix.one_mul]))

theorem coord_right [Fintype ι] (f : κ → ι) (A : Matrix ι (Fin r) ℤ) :
    Aᵀ * coord f = (A.submatrix f id)ᵀ := by
  rw [← coord_left, transpose_mul, transpose_transpose]

theorem first_det (A : Matrix ι (Fin r) ℤ) (e : Split ι r s) :
    ((A.fromCols (coord (right e))).submatrix e id).det = orderedDet A (left e) := by
  have he : (A.fromCols (coord (right e))).submatrix e id =
      fromBlocks (A.submatrix (left e) id) 0 (A.submatrix (right e) id)
        (1 : Matrix (Fin s) (Fin s) ℤ) := by
    ext (i|i) (j|j) <;> simp [left, right, coord, Matrix.one_apply, e.injective.eq_iff]
  rw [he, det_fromBlocks_zero₁₂, det_one, mul_one]
  rfl

theorem second_det (B : Matrix ι (Fin s) ℤ) (e : Split ι r s) :
    (((coord (left e)).fromCols B).submatrix e id).det = orderedDet B (right e) := by
  have he : ((coord (left e)).fromCols B).submatrix e id =
      fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) (B.submatrix (left e) id) 0
        (B.submatrix (right e) id) := by
    ext (i|i) (j|j) <;> simp [left, right, coord, Matrix.one_apply, e.injective.eq_iff]
  rw [he, det_fromBlocks_zero₂₁, det_one, one_mul]
  rfl

end Coordinate

theorem complementary [Fintype ι] {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}
    (h : Aᵀ * B = 0) (e f : Split ι r s) :
    magn A (left e) * magn B (right f) = magn A (left f) * magn B (right e) := by
  classical
  have he := det_pair (A.fromCols (coord (right e))) ((coord (left f)).fromCols B) e f
  rw [first_det, second_det, transpose_fromCols, fromRows_mul_fromCols, h, coord_left (right e) B,
    coord_right, det_fromBlocks_zero₁₂, det_transpose, Int.natAbs_mul] at he
  exact he

end GroupOptimization.Circuits

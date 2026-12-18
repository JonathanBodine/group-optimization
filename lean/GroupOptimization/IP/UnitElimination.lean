import GroupOptimization.TU.Basic

/-!
# Eliminating an entry of a TU matrix

Paper II, Section 10. At a nonzero pivot the inverse of the pivot is
the pivot itself. Use the full Schur complement, keeping the zeroed row
and column so the index types never change.
-/

namespace GroupOptimization.IP.Elimination

open Polyhedra Matrix

variable {I J : Type} {M : Matrix I J ℤ} {r : I} {c : J}

/-- Rank-one update, including the pivot row and column. -/
def erase (M : Matrix I J ℤ) (r : I) (c : J) : Matrix I J ℤ :=
  fun i j ↦ M i j - M i c * M r c * M r j

theorem unit_entry (h : TotallyUnimodular M) (hne : M r c ≠ 0) :
    M r c = 1 ∨ M r c = -1 := by
  obtain ⟨_, _⟩ := abs_le.mp ((sign_iff_abs_le _).mp (h.apply r c))
  omega

theorem erase_row (h : TotallyUnimodular M) (hne : M r c ≠ 0) (j : J) :
    erase M r c r j = 0 := by
  rcases unit_entry h hne with hu | hu <;> simp [erase, hu]

theorem erase_col (h : TotallyUnimodular M) (hne : M r c ≠ 0) (i : I) :
    erase M r c i c = 0 := by
  rcases unit_entry h hne with hu | hu <;> simp [erase, hu]

/-- A one-entry Schur complement on a matrix with a duplicated pivot
row and column. Repetitions are legal in the TU API. -/
theorem erase_tu (h : TotallyUnimodular M) (hne : M r c ≠ 0) :
    TotallyUnimodular (erase M r c) := by
  let A : Mat ℤ 1 1 := fun _ _ ↦ M r c
  let B : Matrix (Fin 1) J ℤ := fun _ j ↦ M r j
  let C : Matrix I (Fin 1) ℤ := fun i _ ↦ M i c
  let f : Fin 1 ⊕ I → I := Sum.elim (fun _ ↦ r) id
  let g : Fin 1 ⊕ J → J := Sum.elim (fun _ ↦ c) id
  have he : fromBlocks A B C M = M.submatrix f g := by
    ext (i | i) (j | j) <;> rfl
  have hu : IsUnit A.det := by
    rw [det_fin_one, Int.isUnit_iff]
    exact unit_entry (M := M) (r := r) (c := c) h hne
  have inv : A⁻¹ = A := by
    apply inv_eq_left_inv
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases unit_entry h hne with e | e <;> simp [A, e, Subsingleton.elim i j]
  have hs := tu_schur A B C M (he ▸ h.submatrix f g) hu
  rw [inv] at hs
  convert hs using 1
  ext i j
  simp only [erase, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
  rfl

end GroupOptimization.IP.Elimination

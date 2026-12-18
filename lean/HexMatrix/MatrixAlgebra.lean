/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrix.DotProduct

public section

/-!
Algebraic laws for dense matrix multiplication.
-/

namespace Hex

universe u v w

namespace Matrix

/-- Folding the indicator-weighted terms `(if i = l then 1 else 0) * f l` over a
duplicate-free list containing `i` picks out exactly `f i`, adding it to the accumulator;
the selection step behind reading a single matrix entry out of a sum. -/
private theorem foldl_indicator_mul_unique {R : Type u} [Lean.Grind.Ring R]
    {n : Nat} (xs : List (Fin n)) (i : Fin n) (f : Fin n → R)
    (hi : i ∈ xs) (hnodup : xs.Nodup) (acc : R) :
    xs.foldl (fun acc l => acc + (if i = l then (1 : R) else 0) * f l) acc =
      acc + f i := by
  induction xs generalizing acc with
  | nil =>
      exact absurd hi List.not_mem_nil
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hi with hieq | hitail
      · subst i
        have hxs_zero :
            ∀ y ∈ xs, (if x = y then (1 : R) else 0) * f y = 0 := by
          intro y hy
          have hxy : x ≠ y := fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ hy)
          rw [ite_eq_right hxy]
          grind
        rw [ite_eq_left rfl, List.foldl_add_eq_self xs _ _ hxs_zero]
        grind
      · have hxi : i ≠ x := by
          intro heq
          rw [← heq] at hnodup
          exact (List.nodup_cons.mp hnodup).1 hitail
        rw [ite_eq_right hxi]
        have hzero : (0 : R) * f x = 0 := by grind
        rw [hzero]
        have hac : acc + (0 : R) = acc := by grind
        rw [hac]
        exact ih hitail (List.nodup_cons.mp hnodup).2 acc

/-- Matrix multiplication associates with matrix-vector multiplication. -/
theorem mul_assoc_vec [Lean.Grind.Ring R]
    (A : Matrix R n m) (B : Matrix R m k) (v : Vector R k) :
    (A * B) * v = A * (B * v) := by
  ext i hi
  let ii : Fin n := ⟨i, hi⟩
  show ((A * B) * v)[ii] = (A * (B * v))[ii]
  simp only [getElem_mulVec, getElem_mul, getElem_row, getElem_col, Vector.dotProduct]
  change
    (List.finRange k).foldl
        (fun acc l =>
          acc + (List.finRange m).foldl (fun acc j => acc + A[ii][j] * B[j][l]) 0 *
            v[l]) 0 =
      (List.finRange m).foldl
        (fun acc j =>
          acc + A[ii][j] *
            (List.finRange k).foldl (fun acc l => acc + B[j][l] * v[l]) 0) 0
  calc
    (List.finRange k).foldl
        (fun acc l =>
          acc + (List.finRange m).foldl (fun acc j => acc + A[ii][j] * B[j][l]) 0 *
            v[l]) 0 =
        (List.finRange k).foldl
          (fun acc l =>
            acc + (List.finRange m).foldl
              (fun acc j => acc + A[ii][j] * B[j][l] * v[l]) 0) 0 := by
          apply List.foldl_add_congr
          intro l _hl
          rw [List.foldl_add_mul_right]
          grind
    _ = (List.finRange m).foldl
        (fun acc j =>
          acc + A[ii][j] *
            (List.finRange k).foldl (fun acc l => acc + B[j][l] * v[l]) 0) 0 := by
          rw [List.foldl_add_comm]
          apply List.foldl_add_congr
          intro j _hj
          rw [← List.foldl_add_mul_left]
          have hzero : A[ii][j] * (0 : R) = 0 := by grind
          rw [hzero]
          apply List.foldl_add_congr
          intro l _hl
          grind

/-- Transpose reverses matrix multiplication over a commutative coefficient type. -/
theorem transpose_mul_of_mul_comm [Lean.Grind.CommRing R]
    (A : Matrix R n m) (B : Matrix R m k) :
    Matrix.transpose (A * B) = Matrix.transpose B * Matrix.transpose A := by
  apply ext_getElem
  intro ii jj
  rw [getElem_transpose, getElem_mul, getElem_mul, row_transpose, col_transpose,
    Vector.dotProduct, Vector.dotProduct]
  apply List.foldl_add_congr
  intro l _hl
  rw [Lean.Grind.CommSemiring.mul_comm]

private theorem getElem_foldl_add_smul [Lean.Grind.CommRing R]
    (c : Vector R n) (rows : Vector (Vector R m) n) (xs : List (Fin n))
    (acc : Vector R m) (j : Fin m) :
    (xs.foldl (fun acc i => acc + c[i] • rows[i]) acc)[j] =
      xs.foldl (fun acc i => acc + rows[i][j] * c[i]) acc[j] := by
  induction xs generalizing acc with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.foldl_cons]
      rw [ih]
      have hstep : (acc + c[i] • rows[i])[j] =
          acc[j] + rows[i][j] * c[i] := by
        change (acc + c[i] • rows[i])[j.val] =
          acc[j.val] + rows[i][j.val] * c[i]
        rw [Vector.getElem_add, Vector.getElem_smul]
        change acc[j.val] + c[i] * rows[i][j.val] =
          acc[j.val] + rows[i][j.val] * c[i]
        grind
      rw [hstep]

/-- A row-vector product with a matrix assembled from rows is the corresponding
linear combination of those rows. -/
theorem vecMul_ofRows [Lean.Grind.CommRing R]
    (c : Vector R n) (rows : Vector (Vector R m) n) :
    vecMul c (ofRows rows) =
      (List.finRange n).foldl (fun acc i => acc + c[i] • rows[i]) 0 := by
  ext j hj
  let jj : Fin m := ⟨j, hj⟩
  show (vecMul c (ofRows rows))[jj] =
    ((List.finRange n).foldl (fun acc i => acc + c[i] • rows[i]) 0)[jj]
  rw [getElem_foldl_add_smul c rows (List.finRange n) 0 jj]
  have hzero : (0 : Vector R m)[jj] = 0 := by
    change (0 : Vector R m)[jj.val] = 0
    rw [Vector.getElem_zero]
  rw [hzero]
  change (c * ofRows rows)[jj] = _
  rw [getElem_vecMul]
  simp only [Vector.dotProduct, getElem_col, getElem_ofRows]

/-- Left-multiplication by the identity matrix leaves a matrix unchanged. -/
@[simp, grind =] theorem identity_mul [Lean.Grind.Ring R] (M : Matrix R n m) :
    (Matrix.identity (R := R) n) * M = M := by
  apply ext_getElem
  intro ii jj
  rw [getElem_mul, Vector.dotProduct]
  calc
    (List.finRange n).foldl
        (fun acc l => acc + (row (Matrix.identity (R := R) n) ii)[l] * (col M jj)[l]) 0 =
        (List.finRange n).foldl
          (fun acc l => acc + (if ii = l then (1 : R) else 0) * M[l][jj]) 0 := by
          apply List.foldl_add_congr
          intro l _hl
          rw [getElem_row, getElem_col, getElem_identity]
    _ = M[ii][jj] := by
          rw [foldl_indicator_mul_unique (List.finRange n) ii (fun l => M[l][jj])
            (List.mem_finRange _) (List.nodup_finRange n) 0]
          grind

end Matrix

end Hex

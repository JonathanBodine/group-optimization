/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrix.Elementary
public import HexMatrix.MatrixAlgebra

public section

/-!
Algebraic properties of elementary row/column operations, shared by matrix clients.

The primitive executable operations live in `HexMatrix.Elementary`. This module
adds the multiplication- and inverse-preservation facts (`rowSwap_mul`,
`rowScale_mul`, `rowAdd_mul`, the `*_transform_mul_preserve` and
`*_inverse_preserve` families, and the column-operation analogues) on which the
row-reduction, span/nullspace, and determinant routines rely.
-/

namespace Hex

universe u

namespace Matrix

/-- Pull a scalar multiple out of the left argument of a dot product when the
left vector is given by `Vector.ofFn (fun k => s * v[k])`. -/
private theorem dotProduct_smul_ofFn_left [Lean.Grind.Ring R]
    (s : R) (v w : Vector R m) :
    (Vector.ofFn fun k => s * v[k]).dotProduct w =
    s * v.dotProduct w := by
  unfold Vector.dotProduct
  rw [← List.foldl_add_mul_left (xs := List.finRange m)
        (f := fun i => v[i] * w[i]) (c := s) (z := 0)]
  have hzero : s * (0 : R) = 0 := by grind
  rw [hzero]
  apply List.foldl_add_congr
  intro i _
  have hofFn : (Vector.ofFn (fun k : Fin m => s * v[k]))[i] = s * v[i] := by
    simp
  rw [hofFn]
  exact Lean.Grind.Semiring.mul_assoc s v[i] w[i]

/-- Distribute the left argument of a dot product over a sum of the form
`Vector.ofFn (fun k => v[k] + s * w[k])`. -/
private theorem dotProduct_add_smul_ofFn_left [Lean.Grind.Ring R]
    (u v w : Vector R m) (s : R) :
    (Vector.ofFn fun k => u[k] + s * v[k]).dotProduct w =
    u.dotProduct w + s * v.dotProduct w := by
  unfold Vector.dotProduct
  -- LHS body: (u[k] + s * v[k]) * w[k] = u[k] * w[k] + s * (v[k] * w[k])
  rw [show (List.finRange m).foldl
        (fun acc i => acc + (Vector.ofFn fun k => u[k] + s * v[k])[i] * w[i]) 0 =
      (List.finRange m).foldl
        (fun acc i => acc + (u[i] * w[i] + s * (v[i] * w[i]))) 0 from ?_]
  · -- Now split the sum
    have hzero : (0 : R) = 0 + s * 0 := by grind
    rw [List.foldl_add_add_of_acc (xs := List.finRange m)
          (f := fun i => u[i] * w[i])
          (g := fun i => s * (v[i] * w[i]))
          (acc := 0) (accF := 0) (accG := s * 0) (h := by grind)]
    -- Pull s out of the second sum
    rw [List.foldl_add_mul_left (xs := List.finRange m)
          (f := fun i => v[i] * w[i]) (c := s) (z := 0)]
  · apply List.foldl_add_congr
    intro i _
    have hofFn : (Vector.ofFn (fun k : Fin m => u[k] + s * v[k]))[i] =
        u[i] + s * v[i] := by
      simp
    rw [hofFn]
    grind

/-- Multiplication by `B` commutes with row swap on the left factor. -/
theorem rowSwap_mul [Lean.Grind.Ring R]
    (A : Matrix R n m) (B : Matrix R m k) (i j : Fin n) :
    rowSwap A i j * B = rowSwap (A * B) i j := by
  apply ext_getElem
  intro rr ll
  rw [getElem_mul (rowSwap A i j) B rr ll, getElem_rowSwap (A * B) i j rr ll]
  by_cases hrj : rr = j
  · rw [ite_eq_left hrj]
    rw [getElem_mul A B i ll]
    have hrow : (rowSwap A i j)[rr] = A[i] := by
      ext k' hk
      let kk : Fin m := ⟨k', hk⟩
      show (rowSwap A i j)[rr][kk] = A[i][kk]
      rw [getElem_rowSwap]; rw [ite_eq_left hrj]
    rw [show row (rowSwap A i j) rr = row A i by simpa [row] using hrow]
  · rw [ite_eq_right hrj]
    by_cases hri : rr = i
    · rw [ite_eq_left hri]
      rw [getElem_mul A B j ll]
      have hrow : (rowSwap A i j)[rr] = A[j] := by
        ext k' hk
        let kk : Fin m := ⟨k', hk⟩
        show (rowSwap A i j)[rr][kk] = A[j][kk]
        rw [getElem_rowSwap]; rw [ite_eq_right hrj, ite_eq_left hri]
      rw [show row (rowSwap A i j) rr = row A j by simpa [row] using hrow]
    · rw [ite_eq_right hri]
      rw [getElem_mul A B rr ll]
      have hrow : (rowSwap A i j)[rr] = A[rr] := by
        ext k' hk
        let kk : Fin m := ⟨k', hk⟩
        show (rowSwap A i j)[rr][kk] = A[rr][kk]
        rw [getElem_rowSwap]; rw [ite_eq_right hrj, ite_eq_right hri]
      rw [show row (rowSwap A i j) rr = row A rr by simpa [row] using hrow]

/-- Multiplication by `B` commutes with the row-add operation on the left
factor. -/
theorem rowAdd_mul [Lean.Grind.Ring R]
    (A : Matrix R n m) (B : Matrix R m k) (src dst : Fin n) (s : R) :
    rowAdd A src dst s * B = rowAdd (A * B) src dst s := by
  apply ext_getElem
  intro rr ll
  rw [getElem_mul (rowAdd A src dst s) B rr ll, getElem_rowAdd (A * B) src dst rr s ll]
  by_cases hrd : rr = dst
  · rw [ite_eq_left hrd]
    rw [getElem_mul A B dst ll, getElem_mul A B src ll]
    rw [show row (rowAdd A src dst s) rr =
        Vector.ofFn (fun k' => A[dst][k'] + s * A[src][k']) by
      rw [hrd]
      exact row_rowAdd_dst A src dst s]
    exact dotProduct_add_smul_ofFn_left A[dst] A[src] (col B ll) s
  · rw [ite_eq_right hrd]
    rw [getElem_mul A B rr ll]
    rw [show row (rowAdd A src dst s) rr = row A rr by
      exact row_rowAdd_of_ne A src s hrd]

/-- Swapping the same two rows twice restores the original matrix. -/
theorem rowSwap_rowSwap (M : Matrix R n m) (i j : Fin n) :
    rowSwap (rowSwap M i j) i j = M := by
  apply ext_getElem
  intro rr kk
  rw [getElem_rowSwap]
  by_cases hrj : rr = j
  · rw [ite_eq_left hrj]
    rw [getElem_rowSwap]
    by_cases hji : i = j
    · simp [hrj, hji]
    · simp [hrj, hji]
  · rw [ite_eq_right hrj]
    by_cases hri : rr = i
    · rw [ite_eq_left hri]
      rw [getElem_rowSwap]
      simp [hri]
    · rw [ite_eq_right hri]
      rw [getElem_rowSwap, ite_eq_right hrj, ite_eq_right hri]

/-- Adding `s` times a distinct source row to a destination row and then
adding `-s` times that source row restores the original matrix. -/
theorem rowAdd_rowAdd_neg [Lean.Grind.Ring R]
    (M : Matrix R n m) {src dst : Fin n} (s : R) (hsrcdst : src ≠ dst) :
    rowAdd (rowAdd M src dst s) src dst (-s) = M := by
  apply ext_getElem
  intro rr kk
  rw [getElem_rowAdd]
  by_cases hrd : rr = dst
  · rw [ite_eq_left hrd]
    rw [getElem_rowAdd, ite_eq_left rfl]
    have hsrc_ne_dst : src ≠ dst := hsrcdst
    rw [getElem_rowAdd, ite_eq_right hsrc_ne_dst]
    grind
  · rw [ite_eq_right hrd]
    rw [getElem_rowAdd, ite_eq_right hrd]

end Matrix
end Hex

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import HexMatrix

public section

/-!
Identification lemmas between `Hex.Matrix` and Mathlib's `Matrix`.

This module exposes a concrete equivalence between the dense executable
`Vector`-based matrix representation used by `HexMatrix` and Mathlib's
function-based `Matrix`, together with the first row-operation correspondence
lemmas needed by downstream determinant and rank lemmas.
-/

open Matrix

namespace HexMatrixMathlib

universe u

/-- The bijection between a {name}`Hex.Matrix` and the Mathlib
{name}`Matrix` with the same entries. -/
@[expose]
def matrixEquiv : Hex.Matrix R n m ≃ Matrix (Fin n) (Fin m) R where
  toFun M := fun i j => M[(i, j)]
  invFun M := Hex.Matrix.ofFn fun i j => M i j
  left_inv M := by
    apply Hex.Matrix.ext_getElem
    intro i j
    exact (Hex.Matrix.getElem_ofFn (fun i j => M[(i, j)]) i j).trans
      (Hex.Matrix.getElem_pair_eq_nested M i j)
  right_inv M := by
    ext i j
    exact (Hex.Matrix.getElem_pair_eq_nested _ i j).trans
      (Hex.Matrix.getElem_ofFn (fun i j => M i j) i j)

/-- `matrixEquiv M` has entry `M[i][j]` at `(i, j)`, so a caller can rewrite
`matrixEquiv M i j` to `M[i][j]` without unfolding the equivalence. -/
@[simp, grind =]
theorem matrixEquiv_apply (M : Hex.Matrix R n m) (i : Fin n) (j : Fin m) :
    matrixEquiv M i j = M[i][j] :=
  Hex.Matrix.getElem_pair_eq_nested M i j

end HexMatrixMathlib

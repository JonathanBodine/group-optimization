/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrixMathlib.Vector
public import HexRowReduce
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

/-!
Rank, row-span, and nullspace correspondence theorems for `hex-matrix-mathlib`.

This module converts the executable `Hex.Matrix` row-reduction data into
Mathlib's function-based matrix model, then states theorems relating
computed rank, span membership, and nullspace bases to Mathlib's
noncomputable linear-algebra definitions.
-/

namespace HexMatrixMathlib

universe u

variable {R : Type u} {n m : Nat}

/-- The executable row combination `Hex.Matrix.vecMul c M` (the linear
combination of the rows of `M` with coefficients `c`) transports under
`vectorEquiv` to Mathlib's `Fintype.linearCombination` over the rows of
`matrixEquiv M`. This identifies the computed row span with Mathlib's span. -/
theorem vectorEquiv_vecMul [CommRing R] (M : Hex.Matrix R n m) (c : Vector R n) :
    vectorEquiv (Hex.Matrix.vecMul c M) =
      Fintype.linearCombination R (_root_.Matrix.row (matrixEquiv M)) (vectorEquiv c) := by
  funext j
  simp only [vectorEquiv_apply]
  unfold Hex.Matrix.vecMul
  change (Hex.Matrix.mulVec (Hex.Matrix.transpose M) c)[j.val] =
    (Fintype.linearCombination R (_root_.Matrix.row (matrixEquiv M)) (vectorEquiv c)) j
  unfold Hex.Matrix.mulVec Hex.Matrix.row Vector.dotProduct Hex.Matrix.transpose
  rw [Hex.Vector.ofFn'_eq_ofFn, Vector.getElem_ofFn j.isLt, foldl_finRange_eq_sum,
    Fintype.linearCombination_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vectorEquiv_apply, matrixEquiv_apply, _root_.Matrix.row_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [mul_comm]
  congr 1
  rw [← Hex.Matrix.getElem_eq_getRow, Hex.Matrix.getElem_ofFn,
    Hex.Matrix.getElem_pair_eq_nested]

end HexMatrixMathlib

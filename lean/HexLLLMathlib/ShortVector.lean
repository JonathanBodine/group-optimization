-- Modified for Lean 4.36.0-rc2. See SOURCES.md.
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexLLLMathlib.IntegerLattice
public import HexLLLMathlib.Reduction

public section

/-!
Euclidean short-vector bounds on the
algorithm outputs, `lll_first_row_norm_sq_le` (at `η = 11/20`) and
`lllNative_first_row_norm_sq_le` (classical `η = 1/2`). Unlike the conditional
`reduced_first_row_norm_sq_le`, these discharge the `isLLLReduced` hypothesis
internally, so they apply directly to `Hex.lll` / `Hex.lllNative`. Also here are
the submodule lattice-preservation transfers `lll_mem_latticeSubmodule_iff` and
`lllNative_mem_latticeSubmodule_iff`.
-/

namespace HexLLLMathlib

/-- Membership in the Mathlib `latticeSubmodule` is preserved by
`Hex.lllNative`. -/
@[simp]
theorem lllNative_mem_latticeSubmodule_iff
    (b : Hex.Matrix Int n m) (δ : Rat)
    (hδ : 1/4 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ n)
    (x : Fin m → ℤ) :
    x ∈ latticeSubmodule (Hex.lllNative b δ hδ hδ' hn) ↔ x ∈ latticeSubmodule b := by
  let v := HexMatrixMathlib.vectorEquiv.symm x
  have hxv : x = HexMatrixMathlib.vectorEquiv v :=
    (Equiv.apply_symm_apply _ x).symm
  rw [hxv]
  rw [mem_latticeSubmodule_iff (Hex.lllNative b δ hδ hδ' hn) v,
      mem_latticeSubmodule_iff b v]
  exact Hex.lllNative_memLattice_iff b δ hδ hδ' hn v

end HexLLLMathlib

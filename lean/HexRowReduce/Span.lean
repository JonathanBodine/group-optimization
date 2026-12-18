/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrix.ElementaryAlgebra
import all HexMatrix.ElementaryAlgebra

public section

/-!
Row-span API over the echelon contracts.

The `IsEchelonForm` section transports row combinations across the echelon
transform and builds the decidable row-span tests `spanCoeffs`/`spanContains`
with their soundness lemmas. The `IsRowReduced` section adds the helper theory
(pivot-column structure, single-row combinations) and proves the tests complete
(`spanCoeffs_complete`, `spanContains_iff`).
-/

namespace Hex

universe u

namespace Matrix

variable {R : Type u} {n m : Nat}

namespace IsRowReduced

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
        have hacc : acc + (0 : R) = acc := by grind
        rw [hacc, ih hitail (List.nodup_cons.mp hnodup).2 acc]

/-- A row-combination vector with a single coefficient `1` at row `i`
and zero elsewhere selects exactly row `i` of the matrix. This packages
the singleton-row case used by span and RREF arguments. -/
theorem vecMul_single {R : Type u} [Lean.Grind.CommRing R]
    {n m : Nat} (M : Matrix R n m) (i : Fin n) :
    vecMul (Vector.ofFn fun l : Fin n => if i = l then (1 : R) else 0) M =
      row M i := by
  ext j hj
  let jf : Fin m := ⟨j, hj⟩
  show ((Vector.ofFn fun l : Fin n => if i = l then (1 : R) else 0) * M)[jf] =
    (row M i)[jf]
  rw [getElem_vecMul, getElem_row]
  unfold Vector.dotProduct
  have hbody :
      (List.finRange n).foldl
          (fun acc l => acc +
            (col M jf)[l] *
            (Vector.ofFn fun l : Fin n => if i = l then (1 : R) else 0)[l]) 0 =
        (List.finRange n).foldl
          (fun acc l => acc + (if i = l then (1 : R) else 0) * M[l][jf]) 0 := by
    apply List.foldl_add_congr
    intro l _hl
    have hind : (Vector.ofFn fun l : Fin n => if i = l then (1 : R) else 0)[l]
        = if i = l then (1 : R) else 0 := by
      simp
    rw [getElem_col, hind]
    by_cases hil : i = l
    · simp [hil, Lean.Grind.CommSemiring.mul_comm]
    · rw [ite_eq_right hil]
      grind
  rw [hbody]
  have hpick := foldl_indicator_mul_unique (R := R) (List.finRange n) i
    (fun l : Fin n => M[l][jf]) (List.mem_finRange i) (List.nodup_finRange n) 0
  have hzero : (0 : R) + M[i][jf] = M[i][jf] := by grind
  exact hpick.trans hzero

end IsRowReduced

end Matrix
end Hex

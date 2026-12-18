/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrix.Basic

public section

/-!
Gram matrices and standard-basis dot products.
-/

universe u v

namespace Vector

/-- Strip standard-basis lookups inside a dotProduct-style foldl body. -/
private theorem foldl_dotProduct_unit_body {R : Type u} [Lean.Grind.CommRing R]
    {n : Nat} (xs : List (Fin n)) (i j : Fin n) (acc : R) :
    xs.foldl
        (fun acc l =>
          acc + (unit R i)[l] * (unit R j)[l]) acc =
      xs.foldl
        (fun acc l =>
          acc + (if i = l then (1 : R) else 0) * (if j = l then (1 : R) else 0)) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [getElem_unit, getElem_unit]
      exact ih (acc + (if i = x then 1 else 0) * (if j = x then 1 else 0))

end Vector

namespace Hex

namespace Matrix

/-- Gram matrix of the rows of a dense matrix. -/
@[expose]
def gramMatrix [Mul R] [Add R] [OfNat R 0] (M : Matrix R n m) : Matrix R n n :=
  ofFn fun i j => (row M i).dotProduct (row M j)

/-- Entry characterization for the Gram matrix of the rows of a dense matrix. -/
@[grind =] theorem getElem_gramMatrix [Mul R] [Add R] [OfNat R 0]
    (M : Matrix R n m) (i j : Fin n) :
    (gramMatrix M)[i][j] = (row M i).dotProduct (row M j) := by
  rw [gramMatrix, getElem_ofFn]

end Matrix

end Hex

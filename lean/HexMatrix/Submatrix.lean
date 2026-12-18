/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrix.Basic

public section

/-!
Principal submatrices and row prefixes.
-/

namespace Hex

universe u

namespace Matrix

/-- Reindex the rows of a matrix by an arbitrary fixed-length tuple. -/
@[expose]
def selectRows (M : Matrix R n m) (rows : Vector (Fin n) k) : Matrix R k m :=
  ofFn fun i j => M[(rows[i], j)]

/-- Leading principal `k × k` submatrix of a square matrix: the top-left block
indexed by `{0, …, k-1}` along both axes. Includes the empty submatrix
(`k = 0`) and is convenient for Bareiss pivot/minor statements. -/
@[expose]
def principalSubmatrix (M : Matrix R n n) (k : Nat) (hk : k ≤ n) : Matrix R k k :=
  ofFn fun i j =>
    let ii : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
    let jj : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
    M[(ii, jj)]

/-- Entry formula for the `k × k` principal submatrix. -/
@[grind =] theorem getElem_principalSubmatrix (M : Matrix R n n) (k : Nat) (hk : k ≤ n)
    (i j : Fin k) :
    (principalSubmatrix M k hk)[i][j] =
      (let ii : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
       let jj : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
       M[ii][jj]) := by
  unfold principalSubmatrix
  rw [getElem_ofFn, getElem_pair_eq_nested]

end Matrix

/-! # Copy-free submatrix views

A `Submatrix R rows cols` is a **view** into a backing `Matrix R N M`: a row/column
offset plus the real-data extent, with the logical `rows × cols` shape carried as
type indices. Reading entry `(i, j)` is pure offset arithmetic into the shared flat
buffer (`base[(r0 + i, c0 + j)]`) when that position holds real data, and `0`
otherwise — the zero-fill lets a view stand for a matrix logically padded past its
data without copying. The backing dims `N, M` never change through a recursion, so
`r0 + i < rhi` (the real-row bound, a prefix of the logical rows) is the exact
real-vs-pad test at every nesting depth. Quadrant-of-a-view is a view (offset
arithmetic, no copy); this is the recursion surface `mulStrassen` runs over
(`HexMatrix/Strassen.lean`). -/

end Hex

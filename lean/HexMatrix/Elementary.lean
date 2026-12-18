/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMatrix.Basic

public section

/-!
Elementary row and column operations.

This module contains the primitive executable row/column operations and their
entrywise access lemmas. Algebraic preservation theorems for multiplication and
inverse tracking live downstream in `HexRowReduce.RowEchelon`.
-/

namespace Hex

universe u

namespace Matrix

/-- Reading the `i`-th materialized row of `M.rows` is `getRow M i`. A stable
bridge (independent of the backing representation) used to route the entrywise
elementary-op proofs through the `.rows` characterization lemmas. -/
private theorem getRow_rows (M : Matrix R n m) (i : Fin n) : M.rows[i] = getRow M i := by
  simp [rows]

/-- Swap rows `i` and `j` in a dense matrix.

Implemented with `Vector.swap`, which updates the dense backing store in place
when `M` is uniquely referenced, rather than reading both rows and writing them
back through two `set`s (which forces a copy of the outer vector). -/
@[expose]
def rowSwap (M : Matrix R n m) (i j : Fin n) : Matrix R n m :=
  M.swap i j

/-- Read an entry of `rowSwap M i j` by cases on the row index: row `j`
returns the original row `i`, row `i` returns the original row `j`, and any
other row is unchanged. -/
theorem getElem_rowSwap (M : Matrix R n m) (i j r : Fin n) (k : Fin m) :
    (rowSwap M i j)[r][k] =
      if r = j then M[i][k] else if r = i then M[j][k] else M[r][k] := by
  rw [rowSwap, getElem_eq_getRow, ← getRow_rows, rows_swap]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    simp_all [getElem_eq_getRow, Fin.ext_iff]

/-- Row `i` of `rowSwap M i j` is the original row `j`. -/
@[simp, grind =] theorem row_rowSwap_left (M : Matrix R n m) (i j : Fin n) :
    row (rowSwap M i j) i = row M j := by
  ext k hk
  let kk : Fin m := ⟨k, hk⟩
  show (row (rowSwap M i j) i)[kk] = (row M j)[kk]
  rw [getElem_row, getElem_row, getElem_rowSwap]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Row `j` of `rowSwap M i j` is the original row `i`. -/
@[simp, grind =] theorem row_rowSwap_right (M : Matrix R n m) (i j : Fin n) :
    row (rowSwap M i j) j = row M i := by
  ext k hk
  let kk : Fin m := ⟨k, hk⟩
  show (row (rowSwap M i j) j)[kk] = (row M i)[kk]
  rw [getElem_row, getElem_row, getElem_rowSwap]
  simp

/-- Any row other than `i` and `j` is unchanged by `rowSwap M i j`. -/
theorem row_rowSwap_of_ne (M : Matrix R n m) {i j r : Fin n}
    (hri : r ≠ i) (hrj : r ≠ j) :
    row (rowSwap M i j) r = row M r := by
  ext k hk
  let kk : Fin m := ⟨k, hk⟩
  show (row (rowSwap M i j) r)[kk] = (row M r)[kk]
  rw [getElem_row, getElem_row, getElem_rowSwap]
  simp [hri, hrj]

/-- Scale row `i` by `c`.

Per-entry in place via {name}`Hex.Matrix.modifyEntries`: each of the row's `m`
entries is a single {name}`Vector.modify` of the flat backing buffer, with no row
materialization, when `M` is uniquely referenced. -/
@[expose]
def rowScale [Mul R] (M : Matrix R n m) (i : Fin n) (c : R) : Matrix R n m :=
  M.modifyEntries i.val fun _ x => c * x

/-- Read an entry of `rowScale M i c` by cases on the row index: row `i`
returns `c * M[i][k]`, any other row is unchanged. -/
theorem getElem_rowScale [Mul R] (M : Matrix R n m) (i r : Fin n) (c : R) (k : Fin m) :
    (rowScale M i c)[r][k] =
      if r = i then c * M[i][k] else M[r][k] := by
  rw [rowScale, getElem_modifyEntries]
  by_cases h : r = i
  · rw [ite_eq_left (congrArg Fin.val h), ite_eq_left h, h]
  · rw [ite_eq_right (fun hv => h (Fin.ext hv)), ite_eq_right h]

/-- Replace row `dst` by `row dst + c * row src`.

The source row is read once into `rsrc` (one contiguous copy, a borrowed read
taken before the write); the subsequent {name}`Hex.Matrix.modifyEntries` then holds the only
live reference to the buffer and updates the `dst` row's entries in place when
the runtime sees it uniquely referenced, with no destination-row
materialization. -/
@[expose]
def rowAdd [Mul R] [Add R] (M : Matrix R n m) (src dst : Fin n) (c : R) : Matrix R n m :=
  let rsrc := getRow M src
  M.modifyEntries dst.val fun k x => x + c * rsrc[k]

/-- Read an entry of `rowAdd M src dst c` by cases on the row index: row `dst`
returns `M[dst][k] + c * M[src][k]`, any other row is unchanged. -/
theorem getElem_rowAdd [Mul R] [Add R]
    (M : Matrix R n m) (src dst r : Fin n) (c : R) (k : Fin m) :
    (rowAdd M src dst c)[r][k] =
      if r = dst then M[dst][k] + c * M[src][k] else M[r][k] := by
  rw [rowAdd, getElem_modifyEntries]
  by_cases h : r = dst
  · rw [ite_eq_left (congrArg Fin.val h), ite_eq_left h, h]
    rw [show (getRow M src)[k] = M[src][k] from rfl]
  · rw [ite_eq_right (fun hv => h (Fin.ext hv)), ite_eq_right h]

/-- Row `dst` of `rowAdd M src dst c` is the pointwise row combination. -/
@[simp, grind =] theorem row_rowAdd_dst [Mul R] [Add R]
    (M : Matrix R n m) (src dst : Fin n) (c : R) :
    row (rowAdd M src dst c) dst =
      Vector.ofFn (fun k => M[dst][k] + c * M[src][k]) := by
  ext k hk
  let kk : Fin m := ⟨k, hk⟩
  show (row (rowAdd M src dst c) dst)[kk] =
    (Vector.ofFn (fun k => M[dst][k] + c * M[src][k]))[kk]
  rw [getElem_row, getElem_rowAdd]
  simp

/-- Any row other than `dst` is unchanged by `rowAdd M src dst c`. -/
theorem row_rowAdd_of_ne [Mul R] [Add R]
    (M : Matrix R n m) (src : Fin n) {dst r : Fin n} (c : R)
    (hrdst : r ≠ dst) :
    row (rowAdd M src dst c) r = row M r := by
  ext k hk
  let kk : Fin m := ⟨k, hk⟩
  show (row (rowAdd M src dst c) r)[kk] = (row M r)[kk]
  rw [getElem_row, getElem_row, getElem_rowAdd]
  simp [hrdst]

/-- `rowAdd` as a single `set` of the combined row. The executable definition
goes through `Vector.modify` for in-place update; this is the value-level
characterization for callers that reason about the result as a `set`. -/
theorem rowAdd_eq_set [Mul R] [Add R] (M : Matrix R n m) (src dst : Fin n) (c : R) :
    rowAdd M src dst c =
      setRow M dst (Vector.ofFn fun k => M[dst][k] + c * M[src][k]) := by
  apply ext_getElem
  intro r k
  rw [getElem_rowAdd]
  by_cases h : r = dst
  · subst h
    rw [setRow_get_self]
    simp [Vector.getElem_ofFn]
  · rw [ite_eq_right h, setRow_row_ne M dst r _ h]

/-- Replace column `dst` by `col dst + c * col src`.

The source column is read once into `csrc` (one contiguous copy, a borrowed read
taken before the write); the subsequent `modifyCol` then holds the only live
reference to the buffer and updates the `dst` column entry of each row in place —
one single-entry `Vector.modify` of the flat buffer per row (`O(n)` writes
total) — when the runtime sees it uniquely referenced, with no row
materialization; the source column is first snapshotted into one owned `O(n)`
vector via borrowed reads. This replaces the former `mapRows` pass, which
materialized and reflattened every row. -/
@[expose]
def colAdd [Mul R] [Add R] (M : Matrix R n m) (src dst : Fin m) (c : R) : Matrix R n m :=
  let csrc := M.col src
  M.modifyCol dst fun i x => x + c * csrc[i]

/-- Read an entry of `colAdd M src dst c` by cases on the column index:
column `dst` returns `M[i][dst] + c * M[i][src]`, any other column is
unchanged. -/
theorem getElem_colAdd [Mul R] [Add R]
    (M : Matrix R n m) (src dst : Fin m) (c : R) (i : Fin n) (j : Fin m) :
    (colAdd M src dst c)[i][j] =
      if j = dst then M[i][j] + c * M[i][src] else M[i][j] := by
  rw [colAdd, getElem_modifyCol]
  by_cases hj : j = dst
  · rw [ite_eq_left hj, ite_eq_left hj, hj, getElem_col]
  · rw [ite_eq_right hj, ite_eq_right hj]

end Matrix

end Hex

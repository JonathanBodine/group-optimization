-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Graph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The two-paths program: memory layout and the interface of the completion step

This file fixes how one instance of Algorithm 5.1 of S. Humeau and D. Pous, *On the Two Paths
Theorem and the Two Disjoint Paths Problem*, arXiv:2505.16431v2 (14 August 2025), Section 5.1,
page 18, sits in the memory of the Word RAM (`GraphMinor/Compute/Basic.lean`), and it states
`CompletionStatement`: what the program for line 9 of Algorithm 5.1 (the call of Algorithm 5.2,
"Computing $P$-completions", page 23) and for the extraction of a crossing in Section 5.3
(pages 22–23) must do.

An instance is a graph `H : SimpleGraph (Fin N)`, a cycle `C = a A b B` of `H`, and a `C`-path `P`
from `a` to `b` that separates `A` from `B`. It is stored as follows (`InstanceAt`):
* register `rN` holds `N` and register `rLenA` holds the length of `A`;
* arrays `aStart`, `aEnd`, `aEnt` hold adjacency lists of `H` (`IsAdjList`);
* array `aCyc` holds the list `a A b B`, and array `aPath` holds the vertex list of `P`.

The completion program reads an instance and either writes a crossing of `C` in `H` (flag `1`) or
writes a list `F` of new edges and a `C`-path `P'` of `H + F` from `a` to `b` (flag `0`) with the
properties that line 10 of Algorithm 5.1 needs: `F` is safe, every vertex of `P'` lies on both
`P'`-sides, and `P'` separates `A` from `B` in `H + F`. Its time is `O(|P'| (N + M + 1))` (flag `0`)
or `O(|P| (N + M + 1))` (flag `1`), where `M` is the number of edges of `H`: one search per edge
added, as in the proof of Proposition 5.9, page 24.

The extraction program is called after a flag-`0` completion when one of the two subinstances of
`H + F` along `P'` (Proposition 5.1, page 16) has a crossing. It writes a crossing of `C` in the
graph `H` itself, not in `H + F`: Section 5.3 builds a crossing of `C` in `H + F` only (see the
correction to Section 5.3 in `corrections/HP25.md`), and how to get one in `H` is still open. Its
time is
`O(|P'| (N + M + 1))`, one search per added edge. It may read the arrays `200` to `299` that the completion run left behind
(`isRecordArr`), so that the completion can pass it any data it needs.

Both programs use registers and arrays from `300` on as scratch space and leave everything below
`300` unchanged, except their outputs.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph

/-! ### Registers and arrays of an instance -/

/-- Array of start offsets of the adjacency lists. -/
abbrev aStart : Arr := 40
/-- Array of end offsets of the adjacency lists. -/
abbrev aEnd : Arr := 41
/-- Array of the entries of the adjacency lists. -/
abbrev aEnt : Arr := 42
/-- Array holding the cycle `a A b B`. -/
abbrev aCyc : Arr := 43
/-- Array holding the vertex list of the path `P`. -/
abbrev aPath : Arr := 44
/-- Array holding the new edges `F` as a flat list `u₀ v₀ u₁ v₁ …`. -/
abbrev aF : Arr := 47
/-! ### Edge lists and the two sides of a path -/

/-- The graph on `Fin N` whose edges are the pairs `l[2i] l[2i+1]` of the flat list `l`. -/
def pairGraph (N : ℕ) (l : List ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ i : ℕ, (l[2 * i]? = some u.1 ∧ l[2 * i + 1]? = some v.1) ∨
    (l[2 * i]? = some v.1 ∧ l[2 * i + 1]? = some u.1)
  symm := ⟨fun _ _ ⟨h, i, hi⟩ => ⟨Ne.symm h, i, hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `l` is a list of new edges for `H` on the vertices of `P`: it has even length, each pair
`l[2i] l[2i+1]` joins two distinct vertices of `P` that are not adjacent in `H`, and no edge is
listed twice. -/
def IsNewEdgeList {N : ℕ} (H : SimpleGraph (Fin N)) (Pv : List (Fin N)) (l : List ℕ) : Prop :=
  Even l.length ∧
  (∀ i, 2 * i + 1 < l.length → ∃ u v : Fin N, l[2 * i]? = some u.1 ∧ l[2 * i + 1]? = some v.1 ∧
    u ≠ v ∧ u ∈ Pv ∧ v ∈ Pv ∧ ¬ H.Adj u v) ∧
  (∀ i j, i < j → 2 * j + 1 < l.length →
    ¬ ((l[2 * i]? = l[2 * j]? ∧ l[2 * i + 1]? = l[2 * j + 1]?) ∨
      (l[2 * i]? = l[2 * j + 1]? ∧ l[2 * i + 1]? = l[2 * j]?)))


/-! ### What an instance in memory is -/

end GraphMinor.Compute.TwoPaths

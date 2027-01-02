-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.StackQueue
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.Graph.Basic

/-!
# Finite graph encodings on vertices `0, …, n - 1`

This file defines word RAM encodings for `SimpleGraph (Fin n)` and connects them to Mathlib's
multigraph type `Graph α β`:

* `GraphMinor.Compute.IsAdjMatrixList` and `GraphMinor.Compute.IsAdjMatrix`: flat `n × n`
  row-major adjacency matrix stored in an array `a_mat` of length `n * n`.
* `GraphMinor.Compute.IsAdjListFamily` and `GraphMinor.Compute.IsAdjList`: adjacency lists stored
  as a CSR/slice family `(a_start, a_end, a_entries)` using `IsListFamily`.
* `GraphMinor.Compute.adjListToMatProg` and `Triple.adjListToMatProg_spec`: builds the `n × n`
  adjacency matrix from adjacency lists in `O(n²)` steps.
* `GraphMinor.Compute.matToAdjListProg` and `Triple.matToAdjListProg_spec`: builds adjacency lists
  from the `n × n` adjacency matrix in `O(n²)` steps.
* `GraphMinor.Compute.underlyingSimpleGraph`, `GraphMinor.Compute.IsEdgeList`,
  `GraphMinor.Compute.edgeListToMatProg`, and `Triple.edgeListToMatProg_spec`: given a multigraph
  `H : Graph α β` with vertex numbering `φ : Fin n ≃ V(H)`, reads off the underlying simple graph
  `SimpleGraph (Fin n)` and builds its adjacency matrix from an edge-endpoint array pair in
  `O(n² + m)` steps.
-/

@[expose] public section

namespace GraphMinor.Compute

/-! ### Arithmetic helpers for row-major `n × n` indexing -/

@[simp]
theorem State.writeArr_arrs_length (s : State) (a a' : Arr) (i v : ℕ) :
    ((s.writeArr a i v).arrs a').length = (s.arrs a').length := by
  by_cases h : a' = a
  · subst h; simp
  · simp [h]

/-! ### Adjacency Matrix and Adjacency List Encodings -/

theorem IsListAt.of_arrs_eq {a_start a_end a_entries : Arr} {u st en : ℕ} {l : List ℕ}
    {s s' : State}
    (h : IsListAt a_start a_end a_entries u st en l s)
    (hs : s'.arrs a_start = s.arrs a_start)
    (he : s'.arrs a_end = s.arrs a_end)
    (hent : s'.arrs a_entries = s.arrs a_entries) :
    IsListAt a_start a_end a_entries u st en l s' := by
  rcases h with ⟨hu_st, hu_en, hen_ent, hdiff, hst, hen, hle, helem⟩
  exact ⟨by simpa [hs] using hu_st, by simpa [he] using hu_en,
    by simpa [hent] using hen_ent, hdiff,
    by simpa [hs] using hst, by simpa [he] using hen,
    hle, fun k hk => by simpa [hent] using helem k hk⟩

/-- A family of lists `lists : Fin n → List ℕ` is an adjacency-list representation of
`G : SimpleGraph (Fin n)` if each `lists u` contains distinct vertex indices `< n` and
`v.1 ∈ lists u ↔ G.Adj u v`. -/
def IsAdjListFamily {n : ℕ} (G : SimpleGraph (Fin n)) (lists : Fin n → List ℕ) : Prop :=
  ∀ u : Fin n,
    (∀ x ∈ lists u, x < n) ∧
    (lists u).Nodup ∧
    (lists u).length ≤ n ∧
    ∀ v : Fin n, v.1 ∈ lists u ↔ G.Adj u v

/-- State predicate stating that arrays `(a_start, a_end, a_entries)` store an adjacency-list
representation `lists` of `G : SimpleGraph (Fin n)`. -/
def IsAdjList {n : ℕ} (G : SimpleGraph (Fin n))
    (a_start a_end a_entries : Arr) (lists : Fin n → List ℕ) (s : State) : Prop :=
  IsListFamily n a_start a_end a_entries lists s ∧
  IsAdjListFamily G lists

theorem IsAdjList.of_arrs_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    {a_start a_end a_entries : Arr} {lists : Fin n → List ℕ} {s s' : State}
    (h : IsAdjList G a_start a_end a_entries lists s)
    (hs : s'.arrs a_start = s.arrs a_start)
    (he : s'.arrs a_end = s.arrs a_end)
    (hent : s'.arrs a_entries = s.arrs a_entries) :
    IsAdjList G a_start a_end a_entries lists s' := by
  rcases h with ⟨⟨ha_s, ha_e, hfam⟩, hlists⟩
  refine ⟨⟨by simpa [hs] using ha_s, by simpa [he] using ha_e, fun u => ?_⟩, hlists⟩
  rcases hfam u with ⟨st, en, hlist⟩
  exact ⟨st, en, hlist.of_arrs_eq hs he hent⟩

/-! ### Building the Adjacency Matrix from Adjacency Lists (`adjListToMatProg`) -/

/-! ### Building Adjacency Lists from the Adjacency Matrix (`matToAdjListProg`) -/

/-! ### Connection to Mathlib's `Graph α β` -/

end GraphMinor.Compute

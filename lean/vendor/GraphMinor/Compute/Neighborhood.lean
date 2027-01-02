-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.BitSet
public import GraphMinor.Compute.BFS
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Vertex Neighborhoods, Degrees into a Subset, and Edge-Meeting Bounds

This file develops reusable combinatorics and Word RAM subroutines for maintaining a vertex subset
`X : Finset (Fin n)`, its external neighborhood `extNeighborhood G X`, and vertex degrees into a
subset `degInto G S u`:

1. `extNeighborhood G X`: vertices in `V(G) \ X` adjacent in `G` to at least one vertex of `X`.
2. `degInto G S u`: number of neighbors of `u` in `G` that belong to `S`.
3. `edgesMetBy G X`: edges of `G` with at least one endpoint in `X`, together with the exact
   recurrence when `X` is expanded by a vertex `v ∈ extNeighborhood G X`.
4. Connectedness preservation for induced subgraphs `G.induce (X : Set (Fin n))` when starting from
   a singleton `{v₀}` and repeatedly adding vertices from `extNeighborhood G X`.
5. Word RAM programs `initSingletonNeighborhoodProg`, `expandNeighborhoodProg`,
   `computeDegIntoProg`, and `findLowDegVertexProg`.
-/

@[expose] public section

namespace GraphMinor.Compute

open scoped BigOperators

/-! ### Section 1: Pure Definitions and Combinatorial Lemmas -/

/-- Number of neighbors of `u` in `G` that lie in `S`. -/
noncomputable def degInto {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  haveI := Classical.decRel G.Adj
  (Finset.univ.filter (fun w : Fin n => w ∈ S ∧ G.Adj u w)).card

/-- The set of edges of `G` with both endpoints in `Y`. -/
noncomputable def edgesInSet {n : ℕ} (G : SimpleGraph (Fin n))
    (Y : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  haveI := Classical.decRel G.Adj
  haveI := Classical.decPred (fun e : Sym2 (Fin n) => ∀ u ∈ e, u ∈ Y)
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ Y)

@[simp]
theorem mem_edgesInSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Y : Finset (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edgesInSet G Y ↔ e ∈ G.edgeFinset ∧ ∀ u ∈ e, u ∈ Y := by
  classical
  unfold edgesInSet
  convert Finset.mem_filter

/-! ### Section 2: Word RAM Programs for Maintaining `X`, `N(X)`, and `degInto` -/

/-! ### Section 3: Computing Degrees into a BitSet (`computeDegIntoProg`) -/

/-- Count how many of the first `j` elements of `l` belong to `S`. -/
def countInBitSet {n : ℕ} (S : Finset (Fin n)) (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    countInBitSet S l j +
      if h : j < l.length then
        if hlt : l[j] < n then
          if (⟨l[j], hlt⟩ : Fin n) ∈ S then 1 else 0
        else 0
      else 0

theorem countInBitSet_eq_card_filter {n : ℕ} (S : Finset (Fin n)) (l : List ℕ)
    (hlt : ∀ x ∈ l, x < n) (hnodup : l.Nodup) (j : ℕ) (hj : j ≤ l.length) :
    countInBitSet S l j =
      (S.filter (fun w : Fin n => w.1 ∈ l.take j)).card := by
  induction j with
  | zero => simp [countInBitSet]
  | succ j ih =>
    have hj_lt : j < l.length := by omega
    have hw_lt : l[j] < n := hlt l[j] (List.getElem_mem hj_lt)
    let w₀ : Fin n := ⟨l[j], hw_lt⟩
    have hw₀_not : w₀.1 ∉ l.take j := by
      rw [List.mem_iff_getElem]
      rintro ⟨i, hi, heq⟩
      rw [List.length_take] at hi
      rw [List.getElem_take] at heq
      have hne : i ≠ j := by omega
      exact hne ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    rw [countInBitSet, ih (by omega), take_add_one_eq_append_getElem l j hj_lt]
    simp only [hj_lt, hw_lt, ↓reduceDIte]
    by_cases hwS : w₀ ∈ S
    · have hwS' : (⟨l[j], hw_lt⟩ : Fin n) ∈ S := hwS
      simp only [hwS', ↓reduceIte]
      have hset :
          S.filter (fun w : Fin n => w.1 ∈ l.take j ++ [l[j]]) =
            insert w₀ (S.filter (fun w : Fin n => w.1 ∈ l.take j)) := by
        ext u
        simp only [Finset.mem_filter, List.mem_append, List.mem_singleton,
          Finset.mem_insert, Fin.ext_iff, w₀]
        constructor
        · rintro ⟨huS, hu_take | hu_eq⟩
          · exact Or.inr ⟨huS, hu_take⟩
          · exact Or.inl hu_eq
        · rintro (hu_eq | ⟨huS, hu_take⟩)
          · have hu_fin : u = w₀ := Fin.ext hu_eq
            exact ⟨hu_fin ▸ hwS, Or.inr hu_eq⟩
          · exact ⟨huS, Or.inl hu_take⟩
      have hnot_mem : w₀ ∉ S.filter (fun w : Fin n => w.1 ∈ l.take j) := by
        simp [hw₀_not]
      rw [hset, Finset.card_insert_of_notMem hnot_mem]
    · have hwS' : (⟨l[j], hw_lt⟩ : Fin n) ∉ S := hwS
      simp only [hwS', ↓reduceIte]
      have hset :
          S.filter (fun w : Fin n => w.1 ∈ l.take j ++ [l[j]]) =
            S.filter (fun w : Fin n => w.1 ∈ l.take j) := by
        ext u
        simp only [Finset.mem_filter, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨huS, hu_take | hu_eq⟩
          · exact ⟨huS, hu_take⟩
          · exfalso
            have : u = w₀ := Fin.ext hu_eq
            exact hwS (this ▸ huS)
        · rintro ⟨huS, hu_take⟩
          exact ⟨huS, Or.inl hu_take⟩
      rw [hset, Nat.add_zero]

theorem countInBitSet_full_eq_degInto {n : ℕ} {G : SimpleGraph (Fin n)} {lists : Fin n → List ℕ}
    (hlists : IsAdjListFamily G lists) (S : Finset (Fin n)) (u : Fin n) :
    countInBitSet S (lists u) (lists u).length = degInto G S u := by
  classical
  rw [countInBitSet_eq_card_filter S (lists u) (hlists u).1 (hlists u).2.1
    (lists u).length le_rfl, List.take_length]
  unfold degInto
  congr 1
  ext w
  simp [(hlists u).2.2.2 w]

/-! ### Section 4: Finding a Vertex in `S` with Degree `< k` (`findLowDegVertexProg`) -/

end GraphMinor.Compute

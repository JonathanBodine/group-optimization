-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Algorithm64
public import GraphMinor.GM13.Section8a
public import Mathlib.Combinatorics.Graph.Simple

/-!
# Bridge Between `GraphMinor.Compute` and `GraphMinor.GM13`

This file connects the Word RAM algorithmic representations in `GraphMinor.Compute` to the
mathematical definitions and theorems of Graph Minors IX and XIII (`GraphMinor.GM09`,
`GraphMinor.GM13`):

1. **Societies and Crosses (`Alg81Input.toSociety`, `hasCrossInSociety_iff_hasCross`):**
   - Converts a duplicate-free list `L : List α` into a `GM09.CyclicPerm α`
     (`cyclicPermOfNodupList`), and an `Alg81Input` `(G, omega)` into a society
     `x.toSociety : GM09.Society (Fin x.n) (Sym2 (Fin x.n))`.
   - Proves that `CrossesInOmega x.omega p₁ q₁ p₂ q₂` is equivalent to
     `x.toSociety.Ω.Crosses p₁ p₂ q₁ q₂`, that a valid `CrossWitness` yields a cross
     `x.toSociety.IsCross P Q`, and that `HasCrossInSociety x.G x.omega` is equivalent to
     `GM13.HasCross x.toSociety`.
2. **Graphs and Subgraphs (`SimpleGraph.toGMGraph`, `graphOfFinsetSimpleGraph`,
   `MultiDigraph.toGMGraph`):**
   - Converts `SimpleGraph (Fin n)`, induced subgraphs `(Z, C)`, and `MultiDigraph n` into
     `Graph (Fin n) (Sym2 (Fin n))`.
3. **Digraphs and Folios (`MultiDigraph.toGMDigraph`, `MultiDigraph.toEmbeddedGMDigraph`,
   `isDeltaFolioRep_iff_hasSameDeltaFolio`, `isIrrelevantVertex_iff_isDeltaFolioRep`):**
   - Converts `MultiDigraph n` (and vertex-embedded subdigraphs `emb : Fin n' → Fin n`) into
     `GM13.Digraph (Fin n) (Fin n × Fin n × ℕ)`.
   - Proves that `dp`'s `δ`-folio representation `IsDeltaFolioRep` (`FolioStatement.lean`) is
     equivalent to `GM13`'s `InDeltaFolio`, `HasSameDeltaFolio`, `HasSameDeltaFolioRel`, and
     `IsIrrelevantVertex`.
-/

@[expose] public section

namespace GraphMinor.Compute

open Set Function Graph SimpleGraph Classical
open GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM13

/-! ## Section 1: Graphs, Cyclic Permutations, Societies, and Crosses -/

/-- Lift a `SimpleGraph.Walk` on `G` to a `GraphWalk` on `Graph.ofSimpleGraph G`. -/
def _root_.SimpleGraph.Walk.toGraphWalk {α : Type*} {G : SimpleGraph α} {u v : α} :
    G.Walk u v → GraphWalk (Graph.ofSimpleGraph G) u v
  | .nil => .nil (Set.mem_univ u)
  | @SimpleGraph.Walk.cons _ _ u w _ h rest =>
      .cons (e := s(u, w)) ⟨rfl, G.mem_edgeSet.mpr h⟩ rest.toGraphWalk

@[simp]
theorem _root_.SimpleGraph.Walk.support_toGraphWalk {α : Type*} {G : SimpleGraph α} {u v : α}
    (W : G.Walk u v) : W.toGraphWalk.support = W.support := by
  induction W with
  | nil => rfl
  | cons _ _ ih =>
    change _ :: _ = _ :: _
    rw [ih]

theorem _root_.SimpleGraph.Walk.isSimple_toGraphWalk {α : Type*} {G : SimpleGraph α} {u v : α}
    {W : G.Walk u v} (hW : W.IsPath) : W.toGraphWalk.IsSimple := by
  unfold GraphWalk.IsSimple
  rw [W.support_toGraphWalk]
  exact hW.support_nodup

/-- Project a `GraphWalk` on `Graph.ofSimpleGraph G` to a `SimpleGraph.Walk` on `G`. -/
def _root_.GraphMinor.Surface.GraphWalk.toSimpleGraphWalk
    {α : Type*} {G : SimpleGraph α} {u v : α} :
    GraphWalk (Graph.ofSimpleGraph G) u v → G.Walk u v
  | .nil _ => .nil
  | .cons h rest => .cons (G.mem_edgeSet.mp (h.1 ▸ h.2)) rest.toSimpleGraphWalk

@[simp]
theorem _root_.GraphMinor.Surface.GraphWalk.support_toSimpleGraphWalk
    {α : Type*} {G : SimpleGraph α} {u v : α}
    (W : GraphWalk (Graph.ofSimpleGraph G) u v) :
    W.toSimpleGraphWalk.support = W.support := by
  induction W with
  | nil _ => rfl
  | cons _ _ ih =>
    change _ :: _ = _ :: _
    rw [ih]

theorem _root_.GraphMinor.Surface.GraphWalk.isPath_toSimpleGraphWalk
    {α : Type*} {G : SimpleGraph α} {u v : α}
    {W : GraphWalk (Graph.ofSimpleGraph G) u v} (hW : W.IsSimple) :
    W.toSimpleGraphWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, W.support_toSimpleGraphWalk]
  exact hW

theorem crosses_mem_and_ne {α : Type*} {Ω : GM09.CyclicPerm α} {p₁ p₂ q₁ q₂ : α}
    (hcr : Ω.Crosses p₁ p₂ q₁ q₂) :
    p₁ ∈ Ω.bar ∧ p₂ ∈ Ω.bar ∧ q₁ ∈ Ω.bar ∧ q₂ ∈ Ω.bar ∧ p₁ ≠ p₂ ∧ q₁ ≠ q₂ := by
  rcases hcr with h | h
  · obtain ⟨_, h13, _, _, h24, _, hv₁, hv₂, hv₃, hv₄, _⟩ := Ω.isClockwise4_iff.mp h
    exact ⟨hv₁, hv₃, hv₂, hv₄, h13, h24⟩
  · obtain ⟨_, h13, _, _, h24, _, hv₁, hv₂, hv₃, hv₄, _⟩ := Ω.isClockwise4_iff.mp h
    exact ⟨hv₄, hv₂, hv₃, hv₁, h24.symm, h13.symm⟩

/-! ## Section 2: Digraphs, Rooted Digraphs, and Folios -/

end GraphMinor.Compute

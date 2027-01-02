-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section11b
public import GraphMinor.GM11.RadialChord

/-!
# The Nest-and-Paths Uncrossing Argument (Graph Minors III, Theorem (4.1))

This file formalizes the uncrossing argument from the proof of **Graph Minors III, Theorem (4.1)**
(pages 59–61), which is used both in **Graph Minors IX, (10.1)** (page 64: *"The proof of (10.1) is
very similar to the proof of [2, Theorem (4.1)], and we omit it."*) and in **Graph Minors XIV,
(9.5), Claim (3)** (page 46: *"By [1, theorem (4.1)], or rather by the proof of that theorem, we
deduce from (1) and (2) that (3)..."*).

Following the proof of Graph Minors III, (4.1) step by step:
1. **Circuit splitting and joining (`IsGraphCircuit.exists_two_paths`,
   `isGraphCircuit_subgraphUnion`)**: any circuit `C` and distinct vertices `v, v' ∈ V(C)` decompose
   `C` into two edge-disjoint paths `Q₁, Q₂` between `v` and `v'` with `V(Q₁) ∩ V(Q₂) = {v, v'}` and
   `Q₁ ∪ Q₂ = C`; conversely, two internally vertex-disjoint and edge-disjoint paths between `v` and
   `v'` form a circuit.
2. **Walk and path intersection decomposition (`path_inter_isPath_or_exists_shorter_subpath`,
   `exists_detour_of_inter_not_path`)**:
   - If a path `P` starts at `a ∈ V(C)` and `C ∩ P` is not a path, then taking the first edge
     `e ∈ E(P) \ E(C)` (whose left endpoint lies in `V(C)`) yields a shorter subpath `P' ≤ P` from
     `V(C)` to the other end of `P` that avoids `e`.
   - More generally, if `(V(C) ∩ V(P)).Nonempty` and `C ∩ P` is not a path, then there is a detour
     subpath `P_sub ≤ P` between distinct vertices `v, v' ∈ V(C) ∩ V(P)` with
     `V(P_sub) ∩ V(C) = {v, v'}`, `Disjoint E(P_sub) E(C)`, and a first edge `e ∈ E(P_sub)` incident
     with `v ∈ V(C)`.
3. **Edge-count minimization (`totalUnionEdges`, `exists_min_totalUnionEdges`)**: among all valid
   pairs `(C, P)` of an `s`-nest `C` and a family `P` of `r` vertex-disjoint paths, choose `(C, P)`
   minimizing `|E(C₁ ∪ ⋯ ∪ C_s ∪ P₁ ∪ ⋯ ∪ P_r)|` (Condition `(1)`).
4. **Boundary shortening move (`totalUnionEdges_lt_of_replace_subpath`)**: replacing `P_i` by a
   subpath `P'_i ≤ P_i` omitting an edge `e ∈ E(P_i)` incident with `V(C_j)` and not in `E(C_j)`
   strictly decreases `totalUnionEdges C P`.
5. **Outer detour move (`totalUnionEdges_lt_of_replace_circuit`)**: replacing `C_j` by
   `P_sub ∪ Q₁` when `P_sub ≤ P_i` is an outer detour between `v, v' ∈ V(C_j)` and `Q₂` has an edge
   `e₀` not in `⋃_k E(P_k)` strictly decreases `totalUnionEdges C P`, establishing Property `(2)`
   (`subpath_to_outer_no_edges_outside`).
6. **Inner detour move (`reroute_path_along_arc`, `disjoint_other_paths_of_no_escape_from_arc`,
   `totalUnionEdges_lt_of_reroute_path`)**: when `P_sub ≤ P_i` is an inner detour between
   `v, v' ∈ V(C_j)` and no path inside `C_j` avoiding `V(P_sub)` connects `V(Q_k)` to the inner/outer
   target, Property `(2)` implies `Disjoint V(Q_k) V(P_{i'})` for all `i' ≠ i`; rerouting `P_i`
   through `Q_k` without `E(P_sub)` preserves pairwise vertex-disjointness of `P` and omits the first
   edge `e₁ ∈ E(P_sub)` (which lies in no `E(C_m)`), strictly decreasing `totalUnionEdges C P`.
7. **Master uncrossing theorem (`nest_uncrossing`, `theorem_10_1`)**: combining these steps proves
   that at a minimum-edge configuration `(C, P)`, every intersection `P_i ∩ C_j` is a path.
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Graph GraphMinor GraphMinor.Surface

universe u v

variable {α : Type u} {β : Type v}

/-! ## 1. Circuit Splitting and Joining on `Graph α β` -/

/-! ## 2. Combinatorial Structure of `C ∩ P`: Prefix Paths, Shorter Subpaths, and Detours -/

/-! ## 3. Rerouting a Path Along a Circuit Arc -/

/-! ## 4. Total Union Edge Count and the Three Strict-Decrease Moves of GM03 (4.1) -/

/-! ## 5. Plane Closed Discs and `GraphDrawing` Bridge Lemmas -/

open Topology Metric

private theorem closure_inter_subset_V_drawing (Γ : Drawing EuclideanPlane) {e f : Set EuclideanPlane}
    (he : e ∈ Γ.E) (hf : f ∈ Γ.E) (hef : e ≠ f) : closure e ∩ closure f ⊆ Γ.V := by
  rintro y ⟨h₁, h₂⟩
  by_contra hy
  exact hef (Γ.edge_eq_of_mem he hf ((Γ.closure_diff_V he).subset ⟨h₁, hy⟩)
    ((Γ.closure_diff_V hf).subset ⟨h₂, hy⟩))

theorem graphDrawingSubgraphU_inter_V {G P : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hPG : P ≤ G) {x : EuclideanPlane}
    (hxP : x ∈ graphDrawingSubgraphU Γ P) (hxV : x ∈ Γ.drawing.V) :
    ∃ v ∈ V(P), x ∈ graphDrawingVertexSet Γ v := by
  let v₀ := Γ.iso.vertexEquiv.symm ⟨x, hxV⟩
  have hv₀_eq : (Γ.iso.vertexEquiv v₀).1 = x :=
    congrArg Subtype.val (Γ.iso.vertexEquiv.apply_symm_apply ⟨x, hxV⟩)
  have hx_mem : x ∈ graphDrawingVertexSet Γ v₀.1 := ⟨v₀.2, hv₀_eq⟩
  have hsub : graphDrawingVertexSet Γ v₀.1 ⊆ graphDrawingSubgraphU Γ P := by
    rw [graphDrawingVertexSet_eq_singleton Γ v₀.2, hv₀_eq, singleton_subset_iff]
    exact hxP
  exact ⟨v₀.1, mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hPG v₀.2 hsub, hx_mem⟩

theorem graphDrawingSubgraphU_inter_of_disjoint_edgeSet {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G EuclideanPlane) (hP₁ : P₁ ≤ G) (hP₂ : P₂ ≤ G)
    (hdisjE : Disjoint E(P₁) E(P₂)) :
    graphDrawingSubgraphU Γ P₁ ∩ graphDrawingSubgraphU Γ P₂ =
      ⋃ v ∈ V(P₁) ∩ V(P₂), graphDrawingVertexSet Γ v := by
  apply subset_antisymm
  · rintro x ⟨hx₁, hx₂⟩
    by_cases hxV : x ∈ Γ.drawing.V
    · obtain ⟨v₁, hv₁P₁, hxv₁⟩ := graphDrawingSubgraphU_inter_V Γ hP₁ hx₁ hxV
      obtain ⟨v₂, hv₂P₂, hxv₂⟩ := graphDrawingSubgraphU_inter_V Γ hP₂ hx₂ hxV
      obtain rfl : v₁ = v₂ := graphDrawingVertexSet_inj Γ hxv₁ hxv₂
      exact mem_iUnion₂.mpr ⟨v₁, ⟨hv₁P₁, hv₂P₂⟩, hxv₁⟩
    · exfalso
      have hnot_vert : ∀ {P : Graph α β}, x ∉ ⋃ v ∈ V(P), graphDrawingVertexSet Γ v := by
        rintro P hx
        obtain ⟨v, _, hvG, rfl⟩ := mem_iUnion₂.mp hx
        exact hxV (Γ.iso.vertexEquiv ⟨v, hvG⟩).2
      have hx₁E : x ∈ ⋃ e ∈ E(P₁), closure (graphDrawingEdgeSet Γ e) :=
        hx₁.resolve_left hnot_vert
      have hx₂E : x ∈ ⋃ e ∈ E(P₂), closure (graphDrawingEdgeSet Γ e) :=
        hx₂.resolve_left hnot_vert
      obtain ⟨e₁, he₁, hxe₁⟩ := mem_iUnion₂.mp hx₁E
      obtain ⟨e₂, he₂, hxe₂⟩ := mem_iUnion₂.mp hx₂E
      have he₁G : e₁ ∈ E(G) := hP₁.edgeSet_mono he₁
      have he₂G : e₂ ∈ E(G) := hP₂.edgeSet_mono he₂
      rw [graphDrawingEdgeSet_eq Γ he₁G] at hxe₁
      rw [graphDrawingEdgeSet_eq Γ he₂G] at hxe₂
      have hne : (Γ.iso.edgeEquiv ⟨e₁, he₁G⟩).1 ≠ (Γ.iso.edgeEquiv ⟨e₂, he₂G⟩).1 := by
        intro h
        have heq : e₁ = e₂ :=
          congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext h))
        exact disjoint_left.mp hdisjE he₁ (heq ▸ he₂)
      exact hxV (closure_inter_subset_V_drawing Γ.drawing
        (Γ.iso.edgeEquiv ⟨e₁, he₁G⟩).2 (Γ.iso.edgeEquiv ⟨e₂, he₂G⟩).2 hne ⟨hxe₁, hxe₂⟩)
  · refine iUnion₂_subset fun v ⟨hv₁, hv₂⟩ x hx =>
      ⟨graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv₁ hx,
       graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv₂ hx⟩

/-! ## 6. Master Uncrossing Theorem (GM03 (4.1) / GM09 (10.1) / GM14 (9.5)) -/


end GraphMinor.GM09

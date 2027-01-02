-- Trimmed from upstream commit 6b9cb9dd for this release.
module
public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a

/-!
# Graph Minors IX, Section 11 (Part 1): Consolidations and Their Cores ((11.6)–(11.10))

This file formalizes (11.6), (11.7), (11.8), (11.9), and (11.10) from Section 11 of
N. Robertson and P. D. Seymour, *Graph Minors. IX. Disjoint crossed paths*,
J. Combin. Theory Ser. B **49** (1990) 40–77 (pages 70–73).
-/

@[expose] public section

namespace GraphMinor.GM09
open Set Graph GraphMinor.Surface GraphMinor.GM06
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-! ## Helper definitions and lemmas for (11.6) -/

/-- The single-edge subgraph `A_e` of `G` consisting of `e` and its ends. -/
def singleEdgeSubgraph (G : Graph α β) (e : β) : Graph α β := (G.induce {u : α | G.Inc e u}).restrict {e}
theorem singleEdgeSubgraph_le (G : Graph α β) (e : β) : singleEdgeSubgraph G e ≤ G :=
  restrict_le.trans (G.induce_le fun _ hu => hu.vertex_mem)
@[simp] theorem edgeSet_singleEdgeSubgraph {G : Graph α β} {e : β} (he : e ∈ E(G)) :
    E(singleEdgeSubgraph G e) = {e} := by
  unfold singleEdgeSubgraph; rw [edgeSet_restrict, inter_eq_right, singleton_subset_iff]
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he; exact ⟨x, y, hxy, ⟨y, hxy⟩, ⟨x, hxy.symm⟩⟩
/-! ## (11.7) and properties of `consolidationBInter` and `consolidationCore` -/

/-! ## Properties of `consolidationCore` and `consolidationCoreSociety` -/
/-! ## (11.8): Partitioning a consolidation along a separation of its core -/

/-! ## Minimal `k`-separations of societies -/

/-! ## (11.9): Minimality of core implies 4-connectivity -/

/-! ## (11.10): Transactions and patterns in a society and its consolidation core -/

end GraphMinor.GM09

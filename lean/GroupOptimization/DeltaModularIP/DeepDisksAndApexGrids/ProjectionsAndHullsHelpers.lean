import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.FlapsAndNodes

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)

lemma projectionsAndHulls_aux_clique (R : RuralCompass α β ι)
    {A x y} (hx : x ∈ R.nd A) (hy : y ∈ R.nd A) (ne : x ≠ y) :
    R.nodeGraph.IsLink (A, s(x,y)) x y := by
  refine ⟨Set.mem_iUnion.mpr ⟨A, hx⟩, Set.mem_iUnion.mpr ⟨A, hy⟩,
    ⟨fun h ↦ ne (Sym2.mk_isDiag_iff.mp h), ?_⟩, rfl⟩
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

lemma projectionsAndHulls_aux_touch (R : RuralCompass α β ι) {X : Graph α β}
    (hX : X ≤ R.K) (c : Connected X) (n : (X.vertexSet ∩ R.nodes).Nonempty)
    {x A} (hx : x ∈ X.vertexSet) (ha : x ∈ (R.flap A).vertexSet) :
    (R.nd A ∩ (X.vertexSet ∩ R.nodes)).Nonempty := by
  obtain ⟨_, node, part, _⟩ := flapsAndNodes R
  by_cases h : x ∈ R.nodes
  · exact ⟨x, node x h A ha, hx, h⟩
  obtain ⟨y, hy, yn⟩ := n
  obtain ⟨P, rfl, rfl⟩ := c.2 x hx y hy
  let T : GraphPath R.K := ⟨P.length, P.vertex, P.edge, fun i ↦ hX.1 (P.mem i),
    fun i ↦ (P.follows i).mono hX⟩
  rcases part T h A ha with ⟨d, _⟩ | ⟨i, _, hi⟩
  · exact (Set.disjoint_left.mp d ⟨Fin.last _, rfl⟩ yn).elim
  exact ⟨_, hi, P.mem i, Set.mem_iUnion.mpr ⟨A, hi⟩⟩

end GroupOptimization.DeltaModularIP
end

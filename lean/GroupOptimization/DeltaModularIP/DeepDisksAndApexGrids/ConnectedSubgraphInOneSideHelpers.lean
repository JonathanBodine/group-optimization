import Challenges.DeltaModularIP.Shared.WorkingSquares
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

lemma GridPathFacts.vertex {G Q : Graph α β} (D : Drawing G)
    (hQ : Q ≤ G) {x} (hx : x ∈ G.vertexSet) (hm : D.pos x ∈ D.image Q) : x ∈ Q.vertexSet := by
  rcases hm with ⟨z, hz, eq⟩ | he
  · exact D.distinct (hQ.1 hz) hx (OnePoint.coe_injective eq) ▸ hz
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp he
  obtain ⟨heQ, z, hz, eq⟩ := Set.mem_iUnion.mp he
  have eq' : z = D.point x := OnePoint.coe_injective eq
  subst z
  exact ((Graph.IsSubgraph.inc_congr hQ heQ).mpr
    (D.avoids e (Graph.IsSubgraph.edgeSet_mono hQ heQ) x hx hz)).vertex_mem

lemma edgeInOneSide_aux_interior {G Q : Graph α β} (D : Drawing G)
    (hQ : Q ≤ G) {e x y} (he : G.IsLink e x y) (off : e ∉ Q.edgeSet) :
    D.edge e \ {D.pos x, D.pos y} ⊆ (D.image Q)ᶜ := by
  rintro _ ⟨⟨z, hz, rfl⟩, ne⟩ h
  have avoid (u) (hu : G.Inc e u) (eq : D.point u = z) : False := by
    apply ne
    rw [← eq]
    rcases hu.eq_or_eq_of_isLink he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with ⟨u, hu, eq⟩ | hf
  · have eq' : D.point u = z := OnePoint.coe_injective eq
    exact avoid u (D.avoids e he.edge_mem u (hQ.1 hu) (eq' ▸ hz : D.point u ∈ D.arc e)) eq'
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hf
  obtain ⟨hfQ, w, hw, eq⟩ := Set.mem_iUnion.mp hf
  have eq' : w = z := OnePoint.coe_injective eq
  subst w
  obtain ⟨u, hu, _, h⟩ := D.meets e he.edge_mem f (Graph.IsSubgraph.edgeSet_mono hQ hfQ)
    (by rintro rfl; contradiction) z ⟨hz, hw⟩
  exact avoid u hu h

lemma connectedSubgraphInOneSide_aux_edge {G Q : Graph α β} (D : Drawing G)
    (hQ : Q ≤ G) {e x y} (he : G.IsLink e x y) (ax : x ∉ Q.vertexSet)
    (ay : y ∉ Q.vertexSet) {U} (hU : Side (D.image Q) U) (hx : D.pos x ∈ U) :
    D.edge e ⊆ U ∧ D.pos y ∈ U := by
  have off : e ∉ Q.edgeSet := fun h ↦ ax ((Graph.IsSubgraph.isLink_iff hQ h).mpr he).left_mem
  have sub : D.edge e ⊆ (D.image Q)ᶜ := by
    intro z hz
    by_cases h : z ∈ ({D.pos x, D.pos y} : Set Sphere)
    · rcases h with rfl | h
      · exact fun a ↦ ax (GridPathFacts.vertex D hQ he.left_mem a)
      rw [Set.mem_singleton_iff] at h
      subst z
      exact fun a ↦ ay (GridPathFacts.vertex D hQ he.right_mem a)
    exact edgeInOneSide_aux_interior D hQ he off ⟨hz, h⟩
  obtain ⟨p, _, hp⟩ := D.joins e x y he
  have con : IsPreconnected (D.edge e) := by
    rw [Drawing.edge, ← hp]
    exact (isPreconnected_range p.continuous).image _ OnePoint.continuous_coe.continuousOn
  have l : D.pos x ∈ D.edge e :=
    ⟨_, hp ▸ (show D.point x ∈ Set.range p from ⟨0, p.source⟩), rfl⟩
  have r : D.pos y ∈ D.edge e :=
    ⟨_, hp ▸ (show D.point y ∈ Set.range p from ⟨1, p.target⟩), rfl⟩
  obtain ⟨z, _, rfl⟩ := hU
  rw [connectedComponentIn_eq hx]
  exact ⟨con.subset_connectedComponentIn l sub, con.subset_connectedComponentIn l sub r⟩

end GroupOptimization.DeltaModularIP
end

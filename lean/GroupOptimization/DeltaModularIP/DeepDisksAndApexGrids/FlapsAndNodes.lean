import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)

/-- Lemma D.18 (Flaps and nodes). A non-node lies in a unique flap with all its incident edges.
Paths from it stay there through the first node, or entirely if none. A node belongs to `R.nd A`
for every flap `A` containing it. Corners are nodes. Each flap is connected and has a node. -/
theorem flapsAndNodes (R : RuralCompass α β ι) :
    (∀ x ∈ R.K.vertexSet, x ∉ R.nodes →
      (∃! A, x ∈ (R.flap A).vertexSet) ∧
      ∀ A, x ∈ (R.flap A).vertexSet → ∀ e, R.K.Inc e x → e ∈ (R.flap A).edgeSet) ∧
    (∀ x ∈ R.nodes, ∀ A, x ∈ (R.flap A).vertexSet → x ∈ R.nd A) ∧
    (∀ P : GraphPath R.K, P.first ∉ R.nodes → ∀ A, P.first ∈ (R.flap A).vertexSet →
      (Disjoint P.vertices R.nodes ∧ P.LiesIn (R.flap A)) ∨
      ∃ i, P.UpTo (R.flap A) R.nodes i ∧ P.vertex i ∈ R.nd A) ∧
    Set.range R.H.corner ⊆ R.nodes ∧
    (∀ A, Connected (R.flap A) ∧ (R.nd A).Nonempty) := by
  have unique (x) (hx : x ∈ R.K.vertexSet) (hn : x ∉ R.nodes) :
      ∃! A, x ∈ (R.flap A).vertexSet := by
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp (R.rural.vertices hx)
    refine ⟨A, hA, fun B hB ↦ ?_⟩
    by_contra ne
    have both : x ∈ R.nd B ∩ R.nd A := R.rural.meet B A ne ▸
      (show x ∈ (R.flap B).vertexSet ∩ (R.flap A).vertexSet from ⟨hB, hA⟩)
    exact hn (Set.mem_iUnion.mpr ⟨A, both.2⟩)
  have edges {x} (hn : x ∉ R.nodes) (A) (hx : x ∈ (R.flap A).vertexSet) (e)
      (he : R.K.Inc e x) : e ∈ (R.flap A).edgeSet := by
    by_contra out
    exact hn (Set.mem_iUnion.mpr ⟨A, hx, Or.inr ⟨e, out, he⟩⟩)
  have node (x) (hn : x ∈ R.nodes) (A) (hx : x ∈ (R.flap A).vertexSet) : x ∈ R.nd A := by
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hn
    by_cases eq : A = B
    · exact eq.symm ▸ hB
    have both : x ∈ R.nd A ∩ R.nd B := by
      rw [← R.rural.meet A B eq]
      exact ⟨hx, hB.1⟩
    exact both.1
  have push (P : GraphPath R.K) (A) (hx : P.first ∈ (R.flap A).vertexSet)
      (i) (hi : ∀ j < i, P.vertex j ∉ R.nodes) :=
    flapsAndNodes_aux_push (R.rural.subgraph A) P i hx
      (fun j hj h ↦ edges (hi _ hj) A h _ (P.follows j).inc_left)
  obtain ⟨con, cor, _⟩ := flapsAndNodes_aux_compass R
  have corners : Set.range R.H.corner ⊆ R.nodes := by
    intro x hx
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp (R.rural.vertices (cor hx))
    exact Set.mem_iUnion.mpr ⟨A, hA, Or.inl hx⟩
  refine ⟨fun x hx hn ↦ ⟨unique x hx hn, edges hn⟩, node, ?_, corners, ?_⟩
  · intro P _ A hx
    by_cases h : Disjoint P.vertices R.nodes
    · obtain ⟨v, e, _⟩ := push P A hx (Fin.last _)
        (fun j _ ↦ Set.disjoint_left.mp h ⟨j, rfl⟩)
      refine .inl ⟨h, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact v i (Fin.le_last _)
      rintro _ ⟨i, rfl⟩
      exact e i (Fin.castSucc_lt_last _)
    obtain ⟨i, hi, prev⟩ := flapsAndNodes_aux_first P R.nodes h
    obtain ⟨v, e, _⟩ := push P A hx i prev
    exact .inr ⟨i, ⟨prev, v, e⟩, node _ hi A (v i le_rfl)⟩
  intro A
  have live : (R.flap A).vertexSet.Nonempty := by
    rcases R.rural.exclusive A with ⟨e, he⟩ | ⟨x, hx, _⟩
    · obtain ⟨x, _, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
      exact ⟨x, h.left_mem⟩
    exact ⟨x, hx⟩
  have reach (x) (hx : x ∈ (R.flap A).vertexSet) :
      ∃ u ∈ R.nd A, ReflTransGen (R.flap A).Adj x u := by
    have hc : R.H.corner 0 ∈ Set.range R.H.corner := ⟨0, rfl⟩
    obtain ⟨P, rfl, endpt⟩ := con.2 x ((R.rural.subgraph A).1 hx) _ (cor hc)
    have last : P.last ∈ R.nodes := endpt.symm ▸ corners hc
    obtain ⟨i, hi, prev⟩ := flapsAndNodes_aux_first P R.nodes
      (Set.not_disjoint_iff.mpr ⟨P.last, ⟨_, rfl⟩, last⟩)
    obtain ⟨v, _, w⟩ := push P A hx i prev
    exact ⟨_, node _ hi A (v _ le_rfl), w⟩
  obtain ⟨u, hu, _⟩ := reach _ live.choose_spec
  refine ⟨⟨live, ?_⟩, u, hu⟩
  intro x hx y hy
  obtain ⟨a, ha, wa⟩ := reach x hx
  obtain ⟨b, hb, wb⟩ := reach y hy
  have w : ReflTransGen (R.flap A).Adj a b := by
    by_cases eq : a = b
    · exact eq ▸ .refl
    obtain ⟨P, rfl, rfl, _⟩ := R.rural.within A a ha b hb eq
    exact flapsAndNodes_aux_walk P
  exact GridPathFacts.path hx (wa.trans (w.trans (GridPathFacts.rev wb)))

end GroupOptimization.DeltaModularIP
end

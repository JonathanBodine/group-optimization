import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.SquareCycles

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

private lemma separationInTheCompass_aux_connected {G : Graph α β} (P : GraphPath G) :
    Connected (G.induce P.vertices) := by
  let X := G.induce P.vertices
  have all (i) : ReflTransGen X.Adj P.first (P.vertex i) := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih =>
      exact ih.tail ⟨P.edge i, P.follows i, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  refine ⟨⟨P.first, 0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact GridPathFacts.path ⟨i, rfl⟩ ((GridPathFacts.rev (all i)).trans (all j))

/-- Lemma D.24 (Separation in the compass). For the fixed drawing and model of
Lemma D.22, every path in K from inside S to outside S meets a vertex of Q(S). -/
theorem separationInTheCompass (R : RuralCompass α β ι) (D : Drawing R.nodeGraph)
    (hD : D.Polygonal) (t : ℤ) (ht : t = ((R.H.h : ℤ) - 20) / 40) (M : GridModel R t)
    (S : Square) (hS : S.Valid t) (P : GraphPath R.K)
    (inside : P.first ∈ compassVertices D (interior (M.disk D S)))
    (outside : P.last ∈ compassVertices D (M.disk D S)ᶜ) :
    (P.vertices ∩ (M.Q S).vertexSet).Nonempty := by
  let B := M.disk D S
  let Q := M.Q S
  obtain ⟨_, disk, _, flap, _⟩ := squareCycles R D hD t ht M S hS
  have sub : Q ≤ R.nodeGraph := by
    refine le_trans (Graph.induce_le ?_) Graph.restrict_le
    rintro x ⟨e, _, he⟩
    exact he.vertex_mem
  obtain ⟨non, node, stay, _⟩ := flapsAndNodes R
  by_contra miss
  have strict {x} (hx : x ∈ P.vertices) (hn : x ∈ R.nodes) (h : D.pos x ∈ B) :
      D.pos x ∈ interior B := by
    by_contra out
    have border : D.pos x ∈ frontier B := ⟨subset_closure h, out⟩
    rw [disk.1] at border
    exact miss ⟨x, hx, GridPathFacts.vertex D sub hn border⟩
  have confined {A u} (hu : u ∈ R.nd A) (hi : D.pos u ∈ interior B) :
      R.nd A ⊆ nodesIn D B := (flap A).resolve_right fun d ↦
    Set.disjoint_left.mp d hu ⟨Set.mem_iUnion.mpr ⟨A, hu⟩, hi⟩
  have start : ∃ u ∈ P.vertices ∩ R.nodes, D.pos u ∈ interior B := by
    rcases inside with ⟨hn, hi⟩ | ⟨_, hn, A, ha, u, hu, hi⟩
    · exact ⟨P.first, ⟨⟨0, rfl⟩, hn⟩, hi⟩
    have all := confined hu hi
    rcases stay P hn A ha with ⟨dis, lies⟩ | ⟨i, _, h⟩
    · have last : P.last ∈ P.vertices := ⟨Fin.last _, rfl⟩
      rcases outside with ⟨n, _⟩ | ⟨hy, ny, A', ha', v, hv, ho⟩
      · exact (Set.disjoint_left.mp dis last n).elim
      have eq := (non _ hy ny).1.unique (lies.1 last) ha'
      subst A'
      exact (ho (all hv).2).elim
    exact ⟨_, ⟨⟨i, rfl⟩, (all h).1⟩, strict ⟨i, rfl⟩ (all h).1 (all h).2⟩
  obtain ⟨u, hu, hi⟩ := start
  let X := R.K.induce P.vertices
  have hX : X ≤ R.K := Graph.induce_le (by rintro _ ⟨i, rfl⟩; exact P.mem i)
  have c : Connected X := separationInTheCompass_aux_connected P
  have n : (X.vertexSet ∩ R.nodes).Nonempty := ⟨u, hu⟩
  obtain ⟨Y, hY, cy, eq⟩ := ((projectionsAndHulls R).2.2.2.1 X hX c n).1
  -- Follow the projected path. Its successive nodes share a flap.
  have all {v} (hv : v ∈ X.vertexSet ∩ R.nodes) : D.pos v ∈ interior B := by
    obtain ⟨T, tu, tv⟩ := cy.2 u (eq.symm ▸ hu) v (eq.symm ▸ hv)
    rw [← tv]
    apply GridPathFacts.along T (fun z ↦ D.pos z ∈ interior B) (tu.symm ▸ hi) _
    intro i ih
    have e := (T.follows i).mono hY
    have pair : (T.edge i).2 = s(T.vertex i.castSucc, T.vertex i.succ) := e.2.2.2
    have ends : ∀ z ∈ s(T.vertex i.castSucc, T.vertex i.succ), z ∈ R.nd (T.edge i).1 :=
      pair ▸ (show ∀ z ∈ (T.edge i).2, z ∈ R.nd (T.edge i).1 from e.2.2.1.2)
    have h := confined (ends _ (Sym2.mem_iff.mpr (Or.inl rfl))) ih
      (ends _ (Sym2.mem_iff.mpr (Or.inr rfl)))
    have mem : T.vertex i.succ ∈ X.vertexSet ∩ R.nodes := eq ▸ T.mem _
    exact strict mem.1 mem.2 h.2
  have last : P.last ∈ X.vertexSet := ⟨Fin.last _, rfl⟩
  rcases outside with ⟨hn, ho⟩ | ⟨_, _, A, ha, v, hv, ho⟩
  · exact ho (interior_subset (all ⟨last, hn⟩))
  obtain ⟨z, hz, h⟩ := projectionsAndHulls_aux_touch R hX c n last ha
  exact ho (confined hz (all h) hv).2

end GroupOptimization.DeltaModularIP
end

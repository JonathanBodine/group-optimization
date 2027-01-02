import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.ProjectionsAndHullsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)

private lemma projectionsAndHulls_aux_flap (R : RuralCompass α β ι)
    {e x y} (he : R.K.IsLink e x y) : ∃ A, (R.flap A).IsLink e x y := by
  obtain ⟨A, hA⟩ := Set.mem_iUnion.mp (R.rural.edges he.edge_mem)
  exact ⟨A, (Graph.IsSubgraph.isLink_iff (R.rural.subgraph A) hA).mpr he⟩

private lemma projectionsAndHulls_aux_chain (R : RuralCompass α β ι) (l : List α)
    (hc : l.IsChain R.K.Adj) (nd : l.Nodup) :
    (l.filter fun v ↦ v ∈ R.nodes).IsChain R.nodeGraph.Adj := by
  obtain ⟨non, node, _⟩ := flapsAndNodes R
  let keep := fun v ↦ decide (v ∈ R.nodes)
  have next (a : α) (s : List α) (hs : (a :: s).IsChain R.K.Adj)
      (A) (ha : a ∈ (R.flap A).vertexSet) (b t)
      (eq : (a :: s).filter keep = b :: t) : b ∈ R.nd A := by
    induction s generalizing a with
    | nil =>
      by_cases h : a ∈ R.nodes
      · simp [keep, h] at eq
        exact eq.1 ▸ node a h A ha
      simp [keep, h] at eq
    | cons c s ih =>
      by_cases h : a ∈ R.nodes
      · simp [keep, h] at eq
        exact eq.1 ▸ node a h A ha
      rw [List.filter_cons_of_neg (by simp [keep, h])] at eq
      obtain ⟨e, he⟩ := hs.rel
      have edge := (non a he.left_mem h).2 A ha e he.inc_left
      exact ih c hs.tail ((Graph.IsSubgraph.isLink_iff (R.rural.subgraph A) edge).mpr he).right_mem eq
  change (l.filter keep).IsChain _
  induction l with
  | nil => exact .nil
  | cons a s ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    have rest := ih hc.tail nd'
    by_cases h : a ∈ R.nodes
    · rw [List.filter_cons_of_pos (by simp [keep, h])]
      cases eq : s.filter keep with
      | nil => exact .singleton _
      | cons b t =>
        rw [eq] at rest
        refine List.isChain_cons_cons.mpr ⟨?_, rest⟩
        have ne : a ≠ b := by
          rintro rfl
          exact fresh (List.mem_filter.mp (show a ∈ s.filter keep by rw [eq]; simp)).1
        cases s with
        | nil => simp at eq
        | cons c s =>
          obtain ⟨e, he⟩ := hc.rel
          obtain ⟨A, hA⟩ := projectionsAndHulls_aux_flap R he
          exact (projectionsAndHulls_aux_clique R (node a h A hA.left_mem)
            (next c s hc.tail A hA.right_mem b t eq) ne).adj
    rw [List.filter_cons_of_neg (by simp [keep, h])]
    exact rest

private lemma projectionsAndHulls_aux_trace (R : RuralCompass α β ι)
    {X : Graph α β} (hX : X ≤ R.K) (c : Connected X) {x y}
    (hx : x ∈ X.vertexSet ∩ R.nodes) (hy : y ∈ X.vertexSet ∩ R.nodes) :
    ReflTransGen (R.nodeGraph.induce (X.vertexSet ∩ R.nodes)).Adj x y := by
  obtain ⟨P, rfl, rfl⟩ := c.2 x hx.1 y hy.1
  let l := List.ofFn P.vertex
  have chain := projectionsAndHulls_aux_chain R l (List.isChain_ofFn.mpr
    fun i hi ↦ ((P.follows ⟨i, Nat.lt_of_succ_lt_succ hi⟩).mono hX).adj)
    (List.nodup_ofFn.mpr P.vertex.injective)
  let s := l.filter (fun v ↦ decide (v ∈ R.nodes))
  have mem (x) (h : x ∈ s) : x ∈ X.vertexSet ∩ R.nodes := by
    obtain ⟨ha, hb⟩ := List.mem_filter.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨P.mem i, of_decide_eq_true hb⟩
  let Y := R.nodeGraph.induce (X.vertexSet ∩ R.nodes)
  have cs : s.IsChain Y.Adj := chain.imp_of_mem_imp fun a b ha hb ⟨e, he⟩ ↦
    ⟨e, he, mem a ha, mem b hb⟩
  have left : P.first ∈ s := List.mem_filter.mpr
    ⟨List.mem_ofFn.mpr ⟨0, rfl⟩, decide_eq_true hx.2⟩
  have right : P.last ∈ s := List.mem_filter.mpr
    ⟨List.mem_ofFn.mpr ⟨Fin.last _, rfl⟩, decide_eq_true hy.2⟩
  cases hs : s with
  | nil => simp [hs] at left
  | cons a t =>
    rw [hs] at cs left right
    have walk (z) (hz : z ∈ a :: t) : ReflTransGen Y.Adj a z := by
      rcases List.mem_cons.mp hz with rfl | h
      · exact .refl
      exact (cs.imp (S := ReflTransGen Y.Adj) (fun _ _ e ↦ .single e)).rel_cons h
    exact (GridPathFacts.rev (walk _ left)).trans (walk _ right)

/-- Lemma D.19 (Projections and hulls). Consecutive distinct nodes on a path or cycle delimit a
segment in one flap, recorded as `e.1` on the projected edge `e`. Paths between nodes project to
walks in the connected node graph. Connected subgraphs containing a node project to connected
subgraphs on their nodes. Edges joining disjoint such subgraphs persist. Hulls cover all incident
edges and are disjoint at node distance greater than two. -/
theorem projectionsAndHulls (R : RuralCompass α β ι) :
    (∀ P : GraphPath R.K, P.first ∈ R.nodes → P.last ∈ R.nodes →
      P.first ≠ P.last → Disjoint P.inner R.nodes →
      ∃ A, P.LiesIn (R.flap A) ∧ P.first ∈ R.nd A ∧ P.last ∈ R.nd A ∧
        ∃ e, R.nodeGraph.IsLink e P.first P.last ∧ e.1 = A) ∧
    (∀ P : GraphPath R.K, P.first ∈ R.nodes → P.last ∈ R.nodes →
      (P.nodeList R.nodes).IsChain R.nodeGraph.Adj) ∧
    Connected R.nodeGraph ∧
    (∀ X ≤ R.K, Connected X → (X.vertexSet ∩ R.nodes).Nonempty →
      (∃ Y ≤ R.nodeGraph, Connected Y ∧ Y.vertexSet = X.vertexSet ∩ R.nodes) ∧
      (∀ X' ≤ R.K, Connected X' → (X'.vertexSet ∩ R.nodes).Nonempty →
        Disjoint X.vertexSet X'.vertexSet → Joined R.K X.vertexSet X'.vertexSet →
        Joined R.nodeGraph (X.vertexSet ∩ R.nodes) (X'.vertexSet ∩ R.nodes)) ∧
      X.vertexSet ⊆ R.hull (X.vertexSet ∩ R.nodes) ∧
      (∀ x ∈ X.vertexSet, ∀ e, R.K.Inc e x → e ∈ R.hullEdges (X.vertexSet ∩ R.nodes))) ∧
    (∀ N ⊆ R.nodes, ∀ N' ⊆ R.nodes,
      (¬ ∃ P : GraphPath R.nodeGraph, P.first ∈ N ∧ P.last ∈ N' ∧ P.length ≤ 2) →
      Disjoint (R.hull N) (R.hull N')) := by
  obtain ⟨non, node, _, corners, _⟩ := flapsAndNodes R
  have sub : R.nodes ⊆ R.K.vertexSet := by
    intro x hx
    obtain ⟨A, ha⟩ := Set.mem_iUnion.mp hx
    exact (R.rural.subgraph A).1 ha.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P first last ne inner
    have pos : 0 < P.length := by
      by_contra! h
      exact ne (congrArg P.vertex (show (0 : Fin (P.length+1)) = Fin.last _ by simp [Fin.ext_iff]; omega))
    let j : Fin P.length := ⟨0, pos⟩
    obtain ⟨A, hA⟩ := projectionsAndHulls_aux_flap R (P.follows j)
    have start : P.first ∈ (R.flap A).vertexSet := hA.left_mem
    obtain ⟨v, e, _⟩ := flapsAndNodes_aux_push (R.rural.subgraph A) P (Fin.last _) start (by
      intro k hk hv
      by_cases eq : k = j
      · exact eq.symm ▸ hA.edge_mem
      have out : P.vertex k.castSucc ∉ R.nodes := by
        apply Set.disjoint_left.mp inner
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro (h | h)
        · exact eq (Fin.ext (congrArg (@Fin.val (P.length + 1)) (P.vertex.injective h)))
        exact hk.ne (P.vertex.injective h)
      exact (non _ (P.mem _) out).2 A hv _ (P.follows k).inc_left)
    have left := node _ first A start
    have right := node _ last A (v _ le_rfl)
    refine ⟨A, ⟨?_, ?_⟩, left, right, _, projectionsAndHulls_aux_clique R left right ne, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact v i (Fin.le_last _)
    rintro _ ⟨i, rfl⟩
    exact e i (Fin.castSucc_lt_last _)
  · intro P _ _
    exact projectionsAndHulls_aux_chain R _ (List.isChain_ofFn.mpr
      fun i hi ↦ (P.follows ⟨i, Nat.lt_of_succ_lt_succ hi⟩).adj)
      (List.nodup_ofFn.mpr P.vertex.injective)
  · refine ⟨⟨R.H.corner 0, corners ⟨0, rfl⟩⟩, ?_⟩
    intro x hx y hy
    exact GridPathFacts.path hx (flapsAndNodes_aux_mono
      (Graph.induce_le (G := R.nodeGraph) Set.inter_subset_right)
      (projectionsAndHulls_aux_trace R le_rfl (flapsAndNodes_aux_compass R).1
        ⟨sub hx, hx⟩ ⟨sub hy, hy⟩))
  · intro X hX c n
    have touch {x A} := projectionsAndHulls_aux_touch R hX c n (x := x) (A := A)
    refine ⟨⟨R.nodeGraph.induce _, Graph.induce_le Set.inter_subset_right,
      ⟨n, fun _ hx _ hy ↦ GridPathFacts.path hx (projectionsAndHulls_aux_trace R hX c hx hy)⟩,
      rfl⟩, ?_, ?_, ?_⟩
    · rintro X' hX' c' n' dis ⟨x, hx, y, hy, e, he⟩
      obtain ⟨A, ha⟩ := projectionsAndHulls_aux_flap R he
      obtain ⟨u, hu, h⟩ := touch hx ha.left_mem
      obtain ⟨v, hv, h'⟩ := projectionsAndHulls_aux_touch R hX' c' n' hy ha.right_mem
      exact ⟨u, h, v, h', (projectionsAndHulls_aux_clique R hu hv
        (fun eq ↦ Set.disjoint_left.mp dis h.1 (eq.symm ▸ h'.1))).adj⟩
    · intro x hx
      obtain ⟨A, ha⟩ := Set.mem_iUnion.mp (R.rural.vertices (hX.1 hx))
      exact Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨touch hx ha, ha⟩⟩
    intro x hx e he
    obtain ⟨A, ha⟩ := projectionsAndHulls_aux_flap R he.isLink_other
    exact Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨touch hx ha.left_mem, ha.edge_mem⟩⟩
  intro N hN N' _ apart
  apply Set.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨A, h⟩ := Set.mem_iUnion.mp hy
  obtain ⟨⟨u, hu, un⟩, ay⟩ := Set.mem_iUnion.mp h
  obtain ⟨B, h⟩ := Set.mem_iUnion.mp hy'
  obtain ⟨⟨v, hv, vn⟩, by'⟩ := Set.mem_iUnion.mp h
  have short {a b A} (ha : a ∈ R.nd A) (hb : b ∈ R.nd A) (P : GraphPath R.nodeGraph)
      (hp : P.last = a) : ∃ T : GraphPath R.nodeGraph,
        T.first = P.first ∧ T.last = b ∧ T.length ≤ P.length + 1 := by
    by_cases eq : a = b
    · exact ⟨P, rfl, hp.trans eq, by omega⟩
    exact flapsAndNodes_aux_extend P (hp.symm ▸ (projectionsAndHulls_aux_clique R ha hb eq).adj)
  let P := flapsAndNodes_aux_trivial (G := R.nodeGraph) u (hN un)
  have len : P.length = 0 := rfl
  have start : P.first ∈ N := un
  apply apart
  by_cases eq : A = B
  · subst B
    obtain ⟨T, l, r, b⟩ := short hu hv P rfl
    exact ⟨T, l.symm ▸ start, r.symm ▸ vn, by omega⟩
  have both : y ∈ R.nd A ∩ R.nd B := by
    rw [← R.rural.meet A B eq]
    exact ⟨ay, by'⟩
  obtain ⟨T, l, r, b⟩ := short hu both.1 P rfl
  obtain ⟨U, l', r', b'⟩ := short both.2 hv T r
  exact ⟨U, (l'.trans l).symm ▸ start, r'.symm ▸ vn, by omega⟩

end GroupOptimization.DeltaModularIP
end

import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.WorkingSquarePerimeterHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

/-! ## Claims in the proof of Theorem 8.16 -/

variable {R : RuralCompass α β ι}

private lemma reservedGrid_aux_minor (W : WorkingSquares R) :
    ∃ a b : W.reserved.edgeSet → α, (∀ e, W.reserved.IsLink e.val (a e) (b e)) ∧
      HasGridMinor a b (workingSide W.t).toNat := by
  let X := W.reserved
  have ends (e : X.edgeSet) : ∃ a b, X.IsLink e.val a b :=
    Graph.exists_isLink_of_mem_edgeSet e.property
  choose a b he using ends
  have vert (q : Index W.t) (hq : q.val ∈ W.x.points) :
      (W.M.X q).vertexSet ⊆ X.vertexSet :=
    fun _ h ↦ Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq,h⟩⟩
  have le (q : Index W.t) (hq : q.val ∈ W.x.points) : W.M.X q ≤ X := by
    refine ⟨vert q hq, ?_⟩
    intro e x y h
    exact ⟨⟨Or.inl (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq,h.edge_mem⟩⟩),
      h.mono (W.M.subgraph q)⟩, vert _ hq h.left_mem, vert _ hq h.right_mem⟩
  have bridge (l : GridLink W.t) (h : l.q.val ∈ W.x.points) (h' : l.q'.val ∈ W.x.points) :
      ∃ e : X.edgeSet,
        (a e ∈ (W.M.X l.q).vertexSet ∧ b e ∈ (W.M.X l.q').vertexSet) ∨
        (a e ∈ (W.M.X l.q').vertexSet ∧ b e ∈ (W.M.X l.q).vertexSet) := by
    obtain ⟨x, hx, y, hy, g⟩ := W.M.joins l
    have f : X.IsLink (W.M.e l) x y :=
      ⟨⟨Or.inr ⟨l, ⟨h,h'⟩, rfl⟩, g⟩, vert _ h hx, vert _ h' hy⟩
    let e : X.edgeSet := ⟨_, f.edge_mem⟩
    refine ⟨e, ?_⟩
    rcases (he e).eq_and_eq_or_eq_and_eq f with ⟨l,r⟩ | ⟨l,r⟩
    · exact Or.inl ⟨l.symm ▸ hx, r.symm ▸ hy⟩
    exact Or.inr ⟨l.symm ▸ hy, r.symm ▸ hx⟩
  let n := (workingSide W.t).toNat
  have valid := (workingSquarePerimeter_aux_valid W).2.1
  have size := (workingSquarePerimeter_aux_valid W).2.2.2
  let shift (v : GridVertex n) : ℤ × ℤ := (W.x.i + v.1.val, W.x.j + v.2.val)
  have fit (v : GridVertex n) : shift v ∈ W.x.points := by
    have h := valid.1
    have h₁ := v.1.isLt
    have h₂ := v.2.isLt
    unfold n at h₁ h₂
    simp only [shift, Square.points, Set.mem_Icc, Prod.le_def]
    omega
  let q (v : GridVertex n) : Index W.t := ⟨shift v, by
    have := valid.2 (fit v)
    simp only [Set.mem_Icc, Prod.le_def] at this ⊢
    omega⟩
  have inj : Function.Injective q := by
    intro v u eq
    have e : shift v = shift u := congrArg Subtype.val eq
    simpa [shift, Prod.ext_iff, Fin.ext_iff] using e
  refine ⟨a, b, he, fun v ↦ (W.M.X (q v)).vertexSet, ?_, fun v ↦ (W.M.connected _).1, ?_, ?_⟩
  · intro i j x hi hj
    by_contra ne
    exact Set.disjoint_left.mp (W.M.disjoint (inj.ne ne)) hi hj
  · intro v c hc x hx y hy
    obtain ⟨P, rfl, rfl⟩ := (W.M.connected (q v)).2 x hx y hy
    apply GridPathFacts.along P (fun z ↦ c P.first = c z) rfl _
    intro i h
    have f := (P.follows i).mono (le _ (fit v))
    let e : X.edgeSet := ⟨_, f.edge_mem⟩
    apply h.trans
    rcases (he e).eq_and_eq_or_eq_and_eq f with ⟨l,r⟩ | ⟨l,r⟩
    · rw [← l, ← r]
      exact hc e (l.symm ▸ P.mem _) (r.symm ▸ P.mem _)
    rw [← l, ← r]
    exact (hc e (l.symm ▸ P.mem _) (r.symm ▸ P.mem _)).symm
  intro e
  let l : GridLink W.t := ⟨q (Deep.start n e), q (Deep.finish n e), by
    cases e with
    | inl e =>
      left
      simp [q, shift, Deep.start, Deep.finish, Disk.grid, add_assoc]
    | inr e =>
      right
      simp [q, shift, Deep.start, Deep.finish, Disk.grid, add_assoc]⟩
  exact bridge l (fit _) (fit _)

open Filter in
/-- Theorem 8.16, claim (b). The reserved graph contains a model of a grid with s + 1
vertices per side, where s tends to infinity with t. Every vertex and edge
has a witness flap, and every vertex is outside every working square. -/
theorem reservedGrid (W : WorkingSquares R) :
    let X := W.reserved
    (∃ a b : X.edgeSet → α, (∀ e, X.IsLink e.val (a e) (b e)) ∧
      HasGridMinor a b (workingSide W.t).toNat) ∧
    Tendsto workingSide atTop atTop ∧
    (∀ v ∈ X.vertexSet, ∃ A, v ∈ (R.flap A).vertexSet ∧ W.ReservedFlap A) ∧
    (∀ e ∈ X.edgeSet, ∃ A, e ∈ (R.flap A).edgeSet ∧ W.ReservedFlap A) ∧
    ∀ S, W.Working S → X.vertexSet ⊆ compassVertices W.D (W.M.disk W.D S)ᶜ := by
  let X := W.reserved
  obtain ⟨hw, _, dis, _⟩ := workingSquarePerimeter_aux_valid W
  obtain ⟨sides, _, _, confined, _⟩ := squareCycles R W.D W.polygonal W.t W.height W.M W.w hw
  obtain ⟨U, V, hu, hv, ne, _, out, eq⟩ := sides
  have away (q : Index W.t) (hq : q.val ∈ W.x.points) :
      (W.M.Y q).vertexSet ⊆ nodesIn W.D (W.M.disk W.D W.w)ᶜ := by
    intro v h
    refine ⟨(W.M.nodeSubgraph q).1 h, ?_⟩
    rw [eq]
    apply GridPathFacts.outSide hu hv ne
    apply out
    exact Or.inl (Set.mem_iUnion.mpr ⟨q,
      Set.mem_iUnion.mpr ⟨Set.disjoint_left.mp dis hq, Or.inl ⟨_, h, rfl⟩⟩⟩)
  have good (q : Index W.t) (hq : q.val ∈ W.x.points) (A)
      (ha : (R.nd A ∩ ((W.M.X q).vertexSet ∩ R.nodes)).Nonempty) : W.ReservedFlap A := by
    rw [← W.M.vertices] at ha
    refine ⟨⟨q, hq, ha, away q hq⟩, (confined A).resolve_left ?_⟩
    obtain ⟨v, h, h'⟩ := ha
    exact fun sub ↦ (away q hq h').2 (sub h).2
  have hull (q) := ((projectionsAndHulls R).2.2.2.1 _ (W.M.subgraph q)
    (W.M.connected q) (W.M.hasNode q)).2.2
  have witness (v) (hv : v ∈ X.vertexSet) :
      ∃ A, v ∈ (R.flap A).vertexSet ∧ W.ReservedFlap A := by
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hq, h⟩ := Set.mem_iUnion.mp hq
    obtain ⟨A, ha⟩ := Set.mem_iUnion.mp ((hull q).1 h)
    obtain ⟨ha, hv⟩ := Set.mem_iUnion.mp ha
    exact ⟨A, hv, good q hq A ha⟩
  refine ⟨reservedGrid_aux_minor W, ?_, witness, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (2*z+6)] with t ht
    unfold workingSide
    omega
  · intro e he
    obtain ⟨v, w, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h.left_mem
    obtain ⟨hq, hx⟩ := Set.mem_iUnion.mp hq
    obtain ⟨A, ha⟩ := Set.mem_iUnion.mp ((hull q).2 v hx e h.1.2.inc_left)
    obtain ⟨ha, hf⟩ := Set.mem_iUnion.mp ha
    exact ⟨A, hf, good q hq A ha⟩
  intro S hs v h
  obtain ⟨A, ha, ⟨q,hq,⟨u,hu,hy⟩,ho⟩,hd⟩ := witness v h
  have nest := workingSquarePerimeter_aux_nest W hs
  by_cases hn : v ∈ R.nodes
  · exact Or.inl ⟨hn, fun inside ↦ Set.disjoint_left.mp hd
      ((flapsAndNodes R).2.1 _ hn A ha) ⟨hn, nest inside⟩⟩
  exact Or.inr ⟨(R.rural.subgraph A).1 ha, hn, A, ha, u, hu,
    fun inside ↦ (ho hy).2 (interior_subset (nest inside))⟩

end GroupOptimization.DeltaModularIP
end

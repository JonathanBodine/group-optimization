import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.DrawingTheNodeGraphHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.EdgeInOneSideHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.PathMeetsCycleHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.ProjectionsAndHulls
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.SquareCyclesHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.JordanCurvesAndCrosscuts

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

section

variable {R : RuralCompass α β ι} {t : ℤ} {M : GridModel R t} {D : Drawing R.nodeGraph}

private lemma squareCycles_aux_side {Q U : Set Sphere} (hU : Side Q U) :
    U ⊆ Qᶜ ∧ U.Nonempty ∧ IsPreconnected U := by
  obtain ⟨x,hx,rfl⟩ := hU
  exact ⟨connectedComponentIn_subset _ _,⟨_,mem_connectedComponentIn hx⟩,
    isPreconnected_connectedComponentIn⟩

private lemma squareCycles_aux_closed {Q U V : Set Sphere} (hU : Side Q U) (hV : Side Q V)
    (ne : U ≠ V) (curve : Disk.Curve Q) :
    interior (closure U) = U ∧ ClosedDisk (closure U) Q := by
  have su := (squareCycles_aux_side hU).1
  have j := (Disk.jordanCurvesAndCrosscuts.1 Q curve).2
  have fu := (j U hU).1
  have fv := (j V hV).1
  have fr : frontier (closure U) = Q := by
    refine Set.Subset.antisymm (frontier_closure_subset.trans fu.subset) ?_
    rw [frontier_eq_closure_inter_closure,closure_closure]
    exact Set.subset_inter (fu.symm.subset.trans frontier_subset_closure)
      ((fv.symm.subset.trans frontier_subset_closure).trans (closure_mono (GridPathFacts.outSide hU hV ne)))
  have inter : interior (closure U) = U := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra h
      have b : x ∈ frontier U := ⟨interior_subset hx,fun e ↦ h (interior_subset e)⟩
      exact (show x ∈ frontier (closure U) by rwa [fr,← fu]).2 hx
    intro x hx
    by_contra h
    exact su hx (fr.subset (show x ∈ frontier (closure U) from ⟨subset_closure (subset_closure hx),h⟩))
  obtain ⟨f⟩ := curve
  obtain ⟨g,e⟩ := (j U hU).2 f
  refine ⟨inter,fr,g,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨_,eq⟩ := e ⟨_,hx⟩
    rw [show (g x).val = _ from eq]
    simp
  intro hx
  obtain ⟨y,ey⟩ := f.surjective ⟨(g x).val,by simpa using hx⟩
  obtain ⟨hy,eq⟩ := e y
  rw [ey] at eq
  have ex : (⟨y.val,hy⟩ : ↥(closure U)) = x := g.injective (Subtype.ext eq)
  exact ex ▸ y.property

-- Once the two regions have been separated, disk containment and the distance
-- estimate use only the sides and their common frontier.
private def squareCycles_aux_good (M : GridModel R t) (D : Drawing R.nodeGraph) (S : Square) : Prop :=
  (∃ U W, Side (D.image (M.Q S)) U ∧ Side (D.image (M.Q S)) W ∧ U ≠ W ∧
    M.region D (S.expand (-1)).points ⊆ U ∧ M.region D S.pointsᶜ ⊆ W ∧ M.disk D S = closure U ∧
    interior (M.disk D S) = U) ∧ ClosedDisk (M.disk D S) (D.image (M.Q S))

private lemma squareCycles_aux_inside {S} (h : squareCycles_aux_good M D S) :
    Side (D.image (M.Q S)) (interior (M.disk D S)) ∧
    closure (interior (M.disk D S)) = M.disk D S ∧
    M.region D (S.expand (-1)).points ⊆ interior (M.disk D S) ∧
    M.region D S.pointsᶜ ⊆ (M.disk D S)ᶜ := by
  obtain ⟨⟨U,W,hu,hw,ne,a,b,c,k⟩,_⟩ := h
  rw [k,c]
  exact ⟨hu,rfl,a,b.trans (GridPathFacts.outSide hu hw ne)⟩

private lemma squareCycles_aux_edgeInside {S} (h : squareCycles_aux_good M D S)
    {e x y} (he : R.nodeGraph.IsLink e x y) (hx : D.pos x ∈ interior (M.disk D S)) :
    D.edge e ⊆ M.disk D S ∧ D.pos y ∈ M.disk D S := by
  obtain ⟨hu,cl,_⟩ := squareCycles_aux_inside h
  have sub := GridPathFacts.sub M S
  have off : e ∉ (M.Q S).edgeSet := fun k ↦ (squareCycles_aux_side hu).1 hx
    (Or.inl ⟨_, ((Graph.IsSubgraph.isLink_iff sub k).mpr he).left_mem,rfl⟩)
  obtain ⟨V,hv,a,b,c⟩ := edgeInOneSide_aux_general R D _ sub _ _ _ he off
  have eq : V = interior (M.disk D S) := by
    by_contra ne
    exact GridPathFacts.outSide hv hu ne hx b
  rw [eq] at a c
  rw [cl] at c
  refine ⟨fun z hz ↦ ?_,c⟩
  by_cases q : z ∈ ({D.pos x,D.pos y} : Set Sphere)
  · rcases q with rfl | q
    · exact interior_subset hx
    exact (Set.mem_singleton_iff.mp q).symm ▸ c
  exact interior_subset (a ⟨hz,q⟩)

private lemma squareCycles_aux_boundary {S} (h : squareCycles_aux_good M D S) :
    D.image (M.Q S) ⊆ M.disk D S := by
  rw [← h.2.1]
  exact frontier_subset_iff_isClosed.mpr isClosed_closure

private lemma squareCycles_aux_vertex {S} (h : squareCycles_aux_good M D S) {x}
    (hx : x ∈ nodesIn D (M.disk D S)) (off : x ∉ (M.Q S).vertexSet) :
    D.pos x ∈ interior (M.disk D S) := by
  by_contra hn
  exact off (GridPathFacts.vertex D (GridPathFacts.sub M S) hx.1
    (h.2.1.subset ⟨subset_closure hx.2,hn⟩))

private lemma squareCycles_aux_reach {S} (h : squareCycles_aux_good M D S) {x}
    (hx : x ∈ nodesIn D (M.disk D S)) {y} (hy : y ∈ nodesIn D (M.disk D S)ᶜ)
    (P : GraphPath R.nodeGraph) (a : P.first = x) (b : P.last = y) :
    (P.vertices ∩ (M.Q S).vertexSet).Nonempty := by
  by_cases first : x ∈ (M.Q S).vertexSet
  · exact ⟨x,⟨0,a⟩,first⟩
  obtain ⟨hu,cl,_⟩ := squareCycles_aux_inside h
  have off : D.pos y ∈ (D.image (M.Q S))ᶜ := fun k ↦ hy.2 (squareCycles_aux_boundary h k)
  let W := connectedComponentIn (D.image (M.Q S))ᶜ (D.pos y)
  have w : D.pos y ∈ W := mem_connectedComponentIn off
  have ne : interior (M.disk D S) ≠ W := fun e ↦ hy.2
    (interior_subset (show D.pos y ∈ interior (M.disk D S) by rwa [e]))
  exact pathMeetsCycle_aux_general R D _ (GridPathFacts.sub M S) P _ W hu ⟨_,off,rfl⟩ ne
    (a.symm ▸ squareCycles_aux_vertex h hx first) (b.symm ▸ w)

private lemma squareCycles_aux_toward {S} (h : squareCycles_aux_good M D S) {x}
    (hx : x ∈ nodesIn D (M.disk D S)) {y} (hy : y ∈ nodesIn D (M.disk D S)ᶜ) :
    ∃ P : GraphPath R.nodeGraph, P.first = x ∧ P.last ∈ (M.Q S).vertexSet ∧
      D.path P ⊆ M.disk D S := by
  obtain ⟨P,a,b⟩ := (projectionsAndHulls R).2.2.1.2 _ hx.1 _ hy.1
  obtain ⟨i,hi,before⟩ := flapsAndNodes_aux_first P _
    (Set.not_disjoint_iff.mpr (squareCycles_aux_reach h hx hy P a b))
  have mem (j) (le : j ≤ i) : P.vertex j ∈ nodesIn D (M.disk D S) := by
    induction j using Fin.induction with
    | zero => exact (show P.vertex 0 = x from a).symm ▸ hx
    | succ j ih =>
      have lt := j.castSucc_lt_succ.trans_le le
      exact ⟨P.mem _,(squareCycles_aux_edgeInside h (P.follows j)
        (squareCycles_aux_vertex h (ih lt.le) (before _ lt))).2⟩
  refine ⟨flapsAndNodes_aux_take P i,a,hi, Set.union_subset ?_ (Set.iUnion_subset fun j ↦ ?_)⟩
  · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact (mem (j.castLE i.isLt) (Nat.le_of_lt_succ j.isLt)).2
  let k := j.castLE (Nat.le_of_lt_succ i.isLt)
  have l : k.castSucc < i := j.isLt
  exact (squareCycles_aux_edgeInside h (P.follows k)
    (squareCycles_aux_vertex h (mem _ l.le) (before _ l))).1

private lemma squareCycles_aux_image (D : Drawing R.nodeGraph) (M : GridModel R t) (S : Square)
    {U : Set (ℤ × ℤ)} (h : S.boundary ⊆ U) : D.image (M.Q S) ⊆ M.region D U := by
  have edge (e) (he : e ∈ M.cycleEdges S) : D.edge e ⊆ M.region D U := by
    rcases he with ⟨l,a,b,rfl⟩ | ⟨q,l,l',_,P,hl,_,i,rfl⟩
    · exact fun _ hz ↦ Or.inr (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr
        ⟨h a,Set.mem_iUnion.mpr ⟨h b,hz⟩⟩⟩)
    have m : q.val ∈ U := hl.2.2.1.elim (fun e ↦ e.symm ▸ h hl.1) (fun e ↦ e.symm ▸ h hl.2.1)
    exact fun _ hz ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨q,m,Or.inr
      (Set.mem_iUnion₂.mpr ⟨_,(P.follows i).edge_mem,hz⟩)⟩)
  refine Set.union_subset ?_ (Set.iUnion₂_subset (fun e he ↦ edge e ?_))
  · rintro _ ⟨x,⟨e,he,y,k⟩,rfl⟩
    obtain ⟨p,_,hp⟩ := D.joins _ _ _ k
    exact edge e he ⟨_,hp ▸ (show D.point x ∈ Set.range p from ⟨0,p.source⟩),rfl⟩
  obtain ⟨x,y,k⟩ := Graph.exists_isLink_of_mem_edgeSet he
  exact k.1.1

private lemma squareCycles_aux_treePoint (D : Drawing R.nodeGraph) (M : GridModel R t)
    {U : Set (ℤ × ℤ)} {q : Index t} (hq : q.val ∈ U) {x} (hx : x ∈ (M.Y q).vertexSet) :
    D.pos x ∈ M.region D U :=
  Or.inl (Set.mem_iUnion₂.mpr ⟨q,hq,Or.inl ⟨x,hx,rfl⟩⟩)

private lemma squareCycles_aux_far {S} (h : squareCycles_aux_good M D S) (hs : S.Valid t) :
    (nodesIn D (M.disk D S)ᶜ).Nonempty := by
  have a := hs.1
  have b := hs.2 (show (S.i,S.j) ∈ S.points by simp [Square.points,Prod.le_def]; omega)
  simp only [Set.mem_Icc,Prod.le_def] at b
  let q : Index t := ⟨(1,1),by simp [Prod.le_def]; omega⟩
  have n : q.val ∈ S.pointsᶜ := by simp [q,Square.points,Prod.le_def]; omega
  obtain ⟨x,hx⟩ := (M.trees q).1.1
  exact ⟨_,(M.nodeSubgraph _).1 hx,(squareCycles_aux_inside h).2.2.2
    (squareCycles_aux_treePoint D M n hx)⟩

private lemma squareCycles_aux_nest {S S'} (h : squareCycles_aux_good M D S)
    (k : squareCycles_aux_good M D S') (ks : S'.Valid t) :
    (S'.points ⊆ (S.expand (-1)).points → M.disk D S' ⊆ interior (M.disk D S)) ∧
    (Disjoint S'.points S.points → Disjoint (M.disk D S') (M.disk D S)) := by
  obtain ⟨hu,cl,inside,_⟩ := squareCycles_aux_inside h
  obtain ⟨hv,cl',_,outside⟩ := squareCycles_aux_inside k
  obtain ⟨y,hy⟩ := squareCycles_aux_far k ks
  have non : (D.image (M.Q S')).Nonempty := by
    by_contra hn
    have e := Set.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨a,ha,r⟩ := hv
    rw [e,Set.compl_empty,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ] at r
    exact hy.2 (interior_subset (by rw [r]; trivial))
  obtain ⟨z,hz⟩ := non
  have inSide (off : S.boundary ⊆ S'.pointsᶜ) {U} (side : Side (D.image (M.Q S)) U)
      (start : z ∈ U) : M.disk D S' ⊆ U := by
    have pre : IsPreconnected (M.disk D S') := cl' ▸ (squareCycles_aux_side hv).2.2.closure
    have miss := (squareCycles_aux_image D M S off).trans outside
    obtain ⟨p,_,rfl⟩ := side
    rw [connectedComponentIn_eq start]
    exact pre.subset_connectedComponentIn (squareCycles_aux_boundary k hz)
      (fun _ a b ↦ miss b a)
  constructor
  · intro s
    have off : S.boundary ⊆ S'.pointsᶜ := fun _ m u ↦ m.2 (s u)
    exact inSide off hu (inside (squareCycles_aux_image D M S' (fun _ u ↦ s u.1) hz))
  intro dis
  obtain ⟨⟨U,W,hU,hW,ne,_,out,eq,_⟩,_⟩ := h
  have off : S.boundary ⊆ S'.pointsᶜ := fun _ m u ↦ Set.disjoint_left.mp dis u m.1
  have off' : S'.boundary ⊆ S.pointsᶜ := fun _ m u ↦ Set.disjoint_left.mp dis m.1 u
  rw [eq]
  exact Set.disjoint_left.mpr fun _ a b ↦ GridPathFacts.outSide hU hW ne
    (inSide off hW (out (squareCycles_aux_image D M S' off' hz)) a) b

private lemma squareCycles_aux_complete
    (good : ∀ S : Square, S.Valid t → squareCycles_aux_good M D S)
    (S : Square) (hS : S.Valid t) :
    let B := M.disk D S
    let Q := M.Q S
    (∃ U W, Side (D.image Q) U ∧ Side (D.image Q) W ∧ U ≠ W ∧
      M.region D (S.expand (-1)).points ⊆ U ∧ M.region D S.pointsᶜ ⊆ W ∧ B = closure U) ∧
    ClosedDisk B (D.image Q) ∧
    (∀ S' : Square, S'.Valid t →
      (S'.points ⊆ (S.expand (-1)).points → M.disk D S' ⊆ interior B) ∧
      (Disjoint S'.points S.points → Disjoint (M.disk D S') B)) ∧
    (∀ A, R.nd A ⊆ nodesIn D B ∨ Disjoint (R.nd A) (nodesIn D (interior B))) ∧
    (∀ x ∈ nodesIn D B, ∃ P : GraphPath R.nodeGraph,
      P.first = x ∧ P.last ∈ Q.vertexSet ∧ D.path P ⊆ B) ∧
    ((S.expand 2).Valid t →
      let outside := nodesIn D (M.disk D (S.expand 2))ᶜ
      (∀ P : GraphPath R.nodeGraph, P.first ∈ nodesIn D B → P.last ∈ outside → 3 ≤ P.length) ∧
      (∀ N ⊆ nodesIn D B, ∀ N' ⊆ outside, Disjoint (R.hull N) (R.hull N')) ∧
      (∀ q : Index t, q.val ∉ (S.expand 2).points → (M.Y q).vertexSet ⊆ outside) ∧
      (∀ S' : Square, S'.Valid t →
        (Disjoint S'.points (S.expand 2).points → nodesIn D (M.disk D S') ⊆ outside) ∧
        ((S.expand 3).points ⊆ S'.points → (M.Q S').vertexSet ⊆ outside))) := by
  have h := good S hS
  obtain ⟨U,W,hu,hw,ne,a,b,c,_⟩ := h.1
  obtain ⟨y,hy⟩ := squareCycles_aux_far h hS
  refine ⟨⟨U,W,hu,hw,ne,a,b,c⟩,h.2,fun S' hs ↦ squareCycles_aux_nest h (good S' hs) hs,
    ?_,fun x hx ↦ squareCycles_aux_toward h hx hy,?_⟩
  · intro A
    refine or_iff_not_imp_right.mpr fun d ↦ ?_
    obtain ⟨x,hx,m,hi⟩ := Set.not_disjoint_iff.mp d
    intro z hz
    refine ⟨Set.mem_iUnion.mpr ⟨A,hz⟩,?_⟩
    by_cases e : x = z
    · exact e ▸ interior_subset hi
    exact (squareCycles_aux_edgeInside h (projectionsAndHulls_aux_clique R hx hz e) hi).2
  intro h₂
  have h₁ : (S.expand 1).Valid t := by
    refine ⟨by simp only [Square.expand]; have := hS.1; omega, fun q hq ↦ h₂.2 ?_⟩
    simp only [Square.expand, Square.points, Set.mem_Icc, Prod.le_def] at hq ⊢
    omega
  have a₁ := good _ h₁
  have a₂ := good _ h₂
  have n₁ := (squareCycles_aux_nest a₁ h hS).1 (by
    simp only [Square.expand,Square.points,Set.subset_def,Set.mem_Icc,Prod.le_def]
    intro q hq
    omega)
  have n₂ := (squareCycles_aux_nest a₂ a₁ h₁).1 (by
    simp only [Square.expand,Square.points,Set.subset_def,Set.mem_Icc,Prod.le_def]
    intro q hq
    omega)
  let outside := nodesIn D (M.disk D (S.expand 2))ᶜ
  have length (P : GraphPath R.nodeGraph) (f : P.first ∈ nodesIn D (M.disk D S))
      (l : P.last ∈ outside) : 3 ≤ P.length := by
    have first := n₁ f.2
    have last : P.last ∈ nodesIn D (M.disk D (S.expand 1))ᶜ :=
      ⟨l.1,fun e ↦ l.2 (interior_subset (n₂ e))⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := squareCycles_aux_reach a₁
      (show P.first ∈ nodesIn D (M.disk D (S.expand 1)) from ⟨f.1,interior_subset first⟩)
      last P rfl rfl
    have next := n₂ (interior_subset first)
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := squareCycles_aux_reach a₂
      (show P.first ∈ nodesIn D (M.disk D (S.expand 2)) from ⟨f.1,interior_subset next⟩)
      l P rfl rfl
    have bi : D.pos (P.vertex i) ∈ frontier (M.disk D (S.expand 1)) :=
      a₁.2.1.symm.subset (Or.inl ⟨_,hi,rfl⟩)
    have bj : D.pos (P.vertex j) ∈ frontier (M.disk D (S.expand 2)) :=
      a₂.2.1.symm.subset (Or.inl ⟨_,hj,rfl⟩)
    have mi := frontier_subset_iff_isClosed.mpr (show IsClosed (M.disk D (S.expand 1))
      from isClosed_closure) bi
    have mj := frontier_subset_iff_isClosed.mpr (show IsClosed (M.disk D (S.expand 2))
      from isClosed_closure) bj
    have i₀ : i ≠ 0 := by rintro rfl; exact bi.2 first
    have j₀ : j ≠ 0 := by rintro rfl; exact bj.2 next
    have i₁ : i ≠ Fin.last _ := by rintro rfl; exact last.2 mi
    have j₁ : j ≠ Fin.last _ := by rintro rfl; exact l.2 mj
    have ij : i ≠ j := by rintro rfl; exact bj.2 (n₂ mi)
    simp only [ne_eq,Fin.ext_iff,Fin.val_last,Fin.val_zero] at i₀ j₀ i₁ j₁ ij
    omega
  refine ⟨length,?_,?_,?_⟩
  · intro N hn N' hn'
    exact (projectionsAndHulls R).2.2.2.2 N (fun _ q ↦ (hn q).1) N' (fun _ q ↦ (hn' q).1)
      (by rintro ⟨P,f,g,k⟩; have := length P (hn f) (hn' g); omega)
  · intro q hq x hx
    exact ⟨(M.nodeSubgraph _).1 hx,(squareCycles_aux_inside a₂).2.2.2
      (squareCycles_aux_treePoint D M (show q.val ∈ (S.expand 2).pointsᶜ from hq) hx)⟩
  intro S' h'
  constructor
  · intro dis x hx
    exact ⟨hx.1,Set.disjoint_left.mp ((squareCycles_aux_nest a₂ (good _ h') h').2 dis) hx.2⟩
  intro sub x hx
  have off : S'.boundary ⊆ (S.expand 2).pointsᶜ := by
    intro q hq in₂
    have l := sub (show (q.1-1,q.2-1) ∈ (S.expand 3).points by
      simp only [Square.expand,Square.points,Set.mem_Icc,Prod.le_def] at in₂ ⊢; omega)
    have r := sub (show (q.1+1,q.2+1) ∈ (S.expand 3).points by
      simp only [Square.expand,Square.points,Set.mem_Icc,Prod.le_def] at in₂ ⊢; omega)
    apply hq.2
    simp only [Square.expand,Square.points,Set.mem_Icc,Prod.le_def] at l r ⊢
    omega
  exact ⟨(GridPathFacts.sub M _).1 hx,(squareCycles_aux_inside a₂).2.2.2
    (squareCycles_aux_image D M S' off (Or.inl ⟨_,hx,rfl⟩))⟩

private def squareCycles_aux_arc (A : Set Sphere) (x y : Sphere) :=
  ∃ f : Path x y, Function.Injective f ∧ Set.range f = A

private lemma squareCycles_aux_topArc {A : Set Sphere} {x y} (h : squareCycles_aux_arc A x y) :
    Disk.Arc A x y := by
  obtain ⟨f,inj,rfl⟩ := h
  let g := Set.rangeFactorization f
  have cf : Continuous g := f.continuous.subtype_mk _
  have bij : Function.Bijective g := ⟨fun _ _ e ↦ inj (congrArg Subtype.val e),
    Set.rangeFactorization_surjective⟩
  exact ⟨(Equiv.ofBijective g bij).toHomeomorphOfContinuousClosed cf cf.isClosedMap,f.source,f.target⟩

private lemma squareCycles_aux_loop {x : Sphere} (p : Path x x)
    (inj : ∀ s t : unitInterval, s < 1 → t < 1 → p s = p t → s = t) :
    Disk.Curve (Set.range p) := by
  let E := AddCircle.equivIco (1 : ℝ) 0
  let g := AddCircle.liftIco (1 : ℝ) 0 p.extend
  have cf : Continuous g := AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn
  have mem (z) : (E z).val ∈ Set.Ico (0 : ℝ) 1 := by simpa using (E z).property
  let f (z) : unitInterval := ⟨(E z).val,(mem z).1,(mem z).2.le⟩
  have lt (z) : f z < 1 := (mem z).2
  have val (z) : g z = p (f z) := p.extend_apply _
  have gi : Function.Injective g := by
    intro u v e
    rw [val,val] at e
    exact E.injective (Subtype.ext (congrArg (fun w : unitInterval ↦ w.val) (inj _ _ (lt u) (lt v) e)))
  have cover (s : unitInterval) (h : s < 1) : ∃ z, g z = p s := by
    refine ⟨↑s.val,?_⟩
    change AddCircle.liftIco (1 : ℝ) 0 p.extend _ = _
    rw [AddCircle.liftIco_zero_coe_apply (show s.val ∈ Set.Ico (0 : ℝ) 1 from ⟨s.property.1,h⟩)]
    exact p.extend_apply _
  let F : AddCircle (1 : ℝ) → ↥(Set.range p) := fun z ↦ ⟨g z,f z,(val z).symm⟩
  have bij : Function.Bijective F := by
    refine ⟨fun _ _ e ↦ gi (congrArg Subtype.val e),?_⟩
    rintro ⟨_,s,rfl⟩
    rcases (show s ≤ 1 from le_top).eq_or_lt with rfl | l
    · obtain ⟨z,hz⟩ := cover 0 bot_lt_top
      exact ⟨z,Subtype.ext (hz.trans (p.source.trans p.target.symm))⟩
    obtain ⟨z,hz⟩ := cover s l
    exact ⟨z,Subtype.ext hz⟩
  have cF : Continuous F := cf.subtype_mk _
  let e := (Equiv.ofBijective F bij).toHomeomorphOfContinuousClosed cF cF.isClosedMap
  exact ⟨e.symm.trans (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))⟩

private lemma squareCycles_aux_curve {x y : Sphere} {A B}
    (ha : squareCycles_aux_arc A x y) (hb : squareCycles_aux_arc B x y)
    (meet : A ∩ B ⊆ {x,y}) : Disk.Curve (A ∪ B) := by
  obtain ⟨g,ig,rfl⟩ := ha
  obtain ⟨h,ih,rfl⟩ := hb
  have ih' : Function.Injective h.symm := fun _ _ e ↦ unitInterval.symm_bijective.injective (ih e)
  rw [← Path.symm_range h] at meet ⊢
  rw [← Path.trans_range]
  apply squareCycles_aux_loop
  intro s t ls lt eq
  have cross (s t) (e : g s = h.symm t) : (t : ℝ) = 1 ∨ (t : ℝ) = 0 := by
    have q := meet (show h.symm t ∈ _ from ⟨⟨_,e⟩,_,rfl⟩)
    rcases q with q | q
    · exact Or.inl (congrArg Subtype.val (ih' (q.trans h.symm.target.symm)))
    exact Or.inr (congrArg Subtype.val (ih' (q.trans h.symm.source.symm)))
  change s.val < 1 at ls
  change t.val < 1 at lt
  rw [Path.trans_apply,Path.trans_apply] at eq
  apply Subtype.ext
  split_ifs at eq with l k
  · have r := congrArg Subtype.val (ig eq)
    dsimp at r
    linarith
  · have r := cross _ _ eq
    dsimp at r
    rcases r with r | r <;> linarith
  · have r := cross _ _ eq.symm
    dsimp at r
    rcases r with r | r <;> linarith
  have r := congrArg Subtype.val (ih' eq)
  dsimp at r
  linarith

private lemma squareCycles_aux_block {C B A T : Set Sphere}
    (h : frontier (closure C) = A ∪ B) (dis : Disjoint T (A ∪ B))
    (con : IsPreconnected T) (common : (T ∩ closure C).Nonempty) : T ⊆ closure C := by
  intro x hx
  by_contra miss
  obtain ⟨z,hz,k⟩ := isPreconnected_closed_iff.mp con (closure C) (closure (closure C)ᶜ)
    isClosed_closure isClosed_closure (fun y _ ↦ (em (y ∈ closure C)).imp_right (fun h ↦ subset_closure h))
    common ⟨x,hx,subset_closure miss⟩
  exact Set.disjoint_left.mp dis hz (h.subset
    (by rw [frontier_eq_closure_inter_closure,closure_closure]; exact k))

private def squareCycles_aux_contact (O A B E : Set Sphere) : Prop :=
  ∃ T, IsPreconnected T ∧ (T ∩ O).Nonempty ∧ (T ∩ E).Nonempty ∧ Disjoint T (A ∪ B)

-- If the outside region were on the same side as the interior crosscut, its
-- contacts with the two boundary arcs would force it to cross the cut.
private lemma squareCycles_aux_cross {Q U A B C O : Set Sphere} {x y}
    (hu : Side Q U) (curve : Disk.Curve Q) (poly : Disk.Polygonal Q)
    (int : interior (closure U) = U) (fr : frontier (closure U) = Q)
    (a : squareCycles_aux_arc A x y) (pa : Disk.Polygonal A)
    (b : squareCycles_aux_arc B x y) (c : squareCycles_aux_arc C x y)
    (uni : B ∪ C = Q) (meet : B ∩ C = {x,y}) (openA : A \ {x,y} ⊆ U)
    (co : IsPreconnected O) (oo : O ⊆ U) (dis : Disjoint O A)
    (l : squareCycles_aux_contact O A B C) (r : squareCycles_aux_contact O A C B) : False := by
  have disk : Disk.ClosedDisk (closure U) := ⟨Q,U,curve,poly,hu,rfl⟩
  have ne : x ≠ y := by
    obtain ⟨p,h,_⟩ := a
    exact fun e ↦ zero_ne_one (h (p.source.trans (e.trans p.target.symm)))
  have sub : {x,y} ⊆ frontier (closure U) := by
    rw [fr,← uni,← meet]
    exact Set.inter_subset_left.trans Set.subset_union_left
  obtain ⟨V,W,_,_,_,_,_,_,fv,fw,u,i⟩ := Disk.jordanCurvesAndCrosscuts.2 _ _ _ _ _ _
    disk ne (sub (by simp)) (sub (by simp)) (squareCycles_aux_topArc a) pa (by rwa [int])
    (squareCycles_aux_topArc b) (squareCycles_aux_topArc c) (uni.trans fr.symm) meet
  have hit {V W B C : Set Sphere} (fv : frontier (closure V) = A ∪ B)
      (fw : frontier (closure W) = A ∪ C) (i : closure V ∩ closure W = A)
      (side : O ⊆ closure V) (k : squareCycles_aux_contact O A B C) : False := by
    obtain ⟨T,t,⟨z,hz,h⟩,⟨q,hq,e⟩,d⟩ := k
    have v := squareCycles_aux_block fv d t ⟨z,hz,side h⟩ hq
    have w := frontier_subset_iff_isClosed.mpr isClosed_closure (fw.symm.subset (Or.inr e))
    exact Set.disjoint_left.mp d hq (Or.inl (i.subset ⟨v,w⟩))
  have subO : O ⊆ closure V ∪ closure W := by rw [u]; exact oo.trans subset_closure
  by_cases v : O ⊆ closure V
  · exact hit fv fw i v l
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp v
  apply hit fw fv ((Set.inter_comm _ _).trans i) _ r
  intro q hq
  by_contra n
  obtain ⟨t,ht,k⟩ := isPreconnected_closed_iff.mp co _ _ isClosed_closure isClosed_closure subO
    ⟨q,hq,(subO hq).resolve_right n⟩ ⟨z,hz,(subO hz).resolve_left hz'⟩
  exact Set.disjoint_left.mp dis ht (i.subset k)

private lemma squareCycles_aux_regular {Q U : Set Sphere} (hu : Side Q U) (curve : Disk.Curve Q) :
    interior (closure U) = U ∧ ClosedDisk (closure U) Q := by
  by_cases other : ∃ V, Side Q V ∧ U ≠ V
  · obtain ⟨V,hv,ne⟩ := other
    exact squareCycles_aux_closed hu hv ne curve
  have eq : Disk.components Qᶜ = {U} := by
    ext V
    exact ⟨fun h ↦ Set.mem_singleton_iff.mpr (Classical.byContradiction fun e ↦ other ⟨V,h,Ne.symm e⟩),
      fun h ↦ (Set.mem_singleton_iff.mp h).symm ▸ hu⟩
  have := (Disk.jordanCurvesAndCrosscuts.1 Q curve).1
  simp [eq] at this

private def squareCycles_aux_piece (A : Set Sphere) (x y : Sphere) :=
  Disk.Polygonal A ∧ (squareCycles_aux_arc A x y ∨ (x = y ∧ A = {x}))

private lemma squareCycles_aux_union {A B} (a : Disk.Polygonal A) (b : Disk.Polygonal B) :
    Disk.Polygonal (A ∪ B) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  refine ⟨s ∪ t,?_⟩
  ext z
  simp only [Set.mem_union,Set.mem_iUnion,Finset.mem_union]
  grind

private lemma squareCycles_aux_rev {A x y} (a : squareCycles_aux_piece A x y) :
    squareCycles_aux_piece A y x := by
  refine ⟨a.1,?_⟩
  rcases a.2 with ⟨p,i,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨p.symm,fun _ _ h ↦ unitInterval.symm_bijective.injective (i h),p.symm_range⟩
  exact .inr ⟨rfl,rfl⟩

private lemma squareCycles_aux_ends {A x y} (a : squareCycles_aux_piece A x y) :
    x ∈ A ∧ y ∈ A := by
  rcases a.2 with ⟨p,_,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨0,p.source⟩,1,p.target⟩
  simp

private lemma squareCycles_aux_combine {A B x y z}
    (a : squareCycles_aux_piece A x y) (b : squareCycles_aux_piece B y z)
    (meet : ∀ u ∈ A, u ∈ B → u = y) : squareCycles_aux_piece (A ∪ B) x z := by
  refine ⟨squareCycles_aux_union a.1 b.1,?_⟩
  rcases a.2 with ⟨p,i,rfl⟩ | ⟨rfl,rfl⟩
  · rcases b.2 with ⟨q,j,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨p.trans q,drawingTheNodeGraph_aux_trans i j (fun _ h ↦ meet _ h.1 h.2),
        p.trans_range q⟩
    rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (show _ ∈ Set.range p from ⟨1,p.target⟩))]
    exact a.2
  rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (squareCycles_aux_ends b).1)]
  exact b.2

private lemma squareCycles_aux_single (x : ℂ) :
    squareCycles_aux_piece {(x : Sphere)} x x := by
  refine ⟨⟨{(x,x)},?_⟩,.inr ⟨rfl,rfl⟩⟩
  simp

private lemma squareCycles_aux_link (hD : D.Polygonal) {e x y} (he : R.nodeGraph.IsLink e x y) :
    squareCycles_aux_piece (D.edge e) (D.pos x) (D.pos y) := by
  constructor
  · obtain ⟨n,q,_,_,_,parts,_⟩ := hD _ _ _ he
    let f (i : Fin n) := (q i.castSucc,q i.succ)
    refine ⟨Finset.univ.image f,?_⟩
    rw [Drawing.edge,parts,Set.image_iUnion]
    ext z
    simp [f]
  obtain ⟨p,i,hp⟩ := D.joins _ _ _ he
  exact Or.inl ⟨p.map OnePoint.continuous_coe,OnePoint.coe_injective.comp i,
    by rw [Drawing.edge,← hp,← Set.range_comp]; rfl⟩

private lemma squareCycles_aux_endMem {e x} (D : Drawing R.nodeGraph) (he : R.nodeGraph.Inc e x) :
    D.pos x ∈ D.edge e := by
  obtain ⟨y,h⟩ := he
  obtain ⟨p,_,hp⟩ := D.joins _ _ _ h
  exact ⟨_,hp ▸ (show D.point x ∈ Set.range p from ⟨0,p.source⟩),rfl⟩

private lemma squareCycles_aux_meets {e f x y} (D : Drawing R.nodeGraph)
    (he : R.nodeGraph.IsLink e x y) (hf : f ∈ R.nodeGraph.edgeSet) (ne : e ≠ f)
    {z} (hz : z ∈ D.edge e) (hw : z ∈ D.edge f) :
    (z = D.pos x ∧ R.nodeGraph.Inc f x) ∨ (z = D.pos y ∧ R.nodeGraph.Inc f y) := by
  obtain ⟨w,hw',rfl⟩ := hz
  obtain ⟨u,hu,eq⟩ := hw
  obtain rfl := OnePoint.coe_injective eq
  obtain ⟨v,h,k,e⟩ := D.meets _ he.edge_mem _ hf ne _ ⟨hw',hu⟩
  subst u
  rcases h.eq_or_eq_of_isLink he with rfl | rfl
  · exact Or.inl ⟨rfl,k⟩
  exact Or.inr ⟨rfl,k⟩

private lemma squareCycles_aux_disjoint {X Y} (D : Drawing R.nodeGraph)
    (hx : X ≤ R.nodeGraph) (hy : Y ≤ R.nodeGraph) (dis : Disjoint X.vertexSet Y.vertexSet) :
    Disjoint (D.image X) (D.image Y) := by
  apply Set.disjoint_left.mpr
  intro z h k
  rcases h with ⟨v,hv,rfl⟩ | h
  · exact Set.disjoint_left.mp dis hv (GridPathFacts.vertex D hy (hx.1 hv) k)
  obtain ⟨e,he,hz⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨x,y,link⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have off : e ∉ Y.edgeSet := fun a ↦ Set.disjoint_left.mp dis link.left_mem
    ((Graph.IsSubgraph.isLink_iff hy a).mpr (link.mono hx)).left_mem
  have ends : z ∈ ({D.pos x,D.pos y} : Set Sphere) := by
    by_contra hn
    exact edgeInOneSide_aux_interior D hy (link.mono hx) off ⟨hz,hn⟩ k
  rcases ends with rfl | h
  · exact Set.disjoint_left.mp dis link.left_mem
      (GridPathFacts.vertex D hy (hx.1 link.left_mem) k)
  obtain rfl := Set.mem_singleton_iff.mp h
  exact Set.disjoint_left.mp dis link.right_mem
    (GridPathFacts.vertex D hy (hx.1 link.right_mem) k)

private lemma squareCycles_aux_common {X Y} (D : Drawing R.nodeGraph)
    (hx : X ≤ R.nodeGraph) (hy : Y ≤ R.nodeGraph) {w}
    (one : ∀ v ∈ X.vertexSet, v ∈ Y.vertexSet → v = w) {z}
    (h : z ∈ D.image X) (k : z ∈ D.image Y) : z = D.pos w := by
  have cv (v) (hv : v ∈ X.vertexSet) (e : D.pos v = z) : z = D.pos w :=
    e.symm.trans (congrArg D.pos (one v hv
      (GridPathFacts.vertex D hy (hx.1 hv) (e.symm ▸ k))))
  rcases h with ⟨v,hv,eq⟩ | h
  · exact cv _ hv eq
  obtain ⟨e,he,hz⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨x,y,link⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have off : e ∉ Y.edgeSet := by
    intro a
    have b := (Graph.IsSubgraph.isLink_iff hy a).mpr (link.mono hx)
    have eq := (one _ link.left_mem b.left_mem).trans (one _ link.right_mem b.right_mem).symm
    have he := link.mono hx
    exact he.2.2.1.1 (he.2.2.2.symm ▸ (Sym2.mk_isDiag_iff.mpr eq))
  by_contra n
  exact edgeInOneSide_aux_interior D hy (link.mono hx) off
    ⟨hz,fun e ↦ n (e.elim (fun l ↦ cv _ link.left_mem l.symm)
      (fun l ↦ cv _ link.right_mem (Set.mem_singleton_iff.mp l).symm))⟩ k

private def squareCycles_aux_slice (D : Drawing R.nodeGraph)
    {Y : Graph α (NodeEdge α ι)} (P : GraphPath Y) (i j : Fin (P.length+1)) :=
  D.pos '' (P.vertex '' Set.Icc i j) ∪
    {z | ∃ k : Fin P.length, i ≤ k.castSucc ∧ k.succ ≤ j ∧ z ∈ D.edge (P.edge k)}

private lemma squareCycles_aux_in {Y Z : Graph α (NodeEdge α ι)} (D : Drawing R.nodeGraph)
    (P : GraphPath Y) (i j)
    (vert : ∀ k ∈ Set.Icc i j, P.vertex k ∈ Z.vertexSet)
    (edges : ∀ k : Fin P.length, i ≤ k.castSucc → k.succ ≤ j → P.edge k ∈ Z.edgeSet) :
    squareCycles_aux_slice D P i j ⊆ D.image Z := by
  rintro _ (⟨_,⟨k,hk,rfl⟩,rfl⟩ | ⟨k,l,r,hz⟩)
  · exact Or.inl ⟨_,vert _ hk,rfl⟩
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,edges k l r,hz⟩)

private lemma squareCycles_aux_part {Y} (D : Drawing R.nodeGraph)
    (sub : Y ≤ R.nodeGraph) (P : GraphPath Y) (i j) :
    squareCycles_aux_slice D P i j ⊆ D.image (R.nodeGraph.induce (P.vertex '' Set.Icc i j)) :=
  squareCycles_aux_in D P i j (fun k hk ↦ ⟨k,hk,rfl⟩) fun k l r ↦
    Graph.IsLink.edge_mem (show (R.nodeGraph.induce (P.vertex '' Set.Icc i j)).IsLink (P.edge k)
      (P.vertex k.castSucc) (P.vertex k.succ) from
      ⟨(P.follows k).mono sub,⟨_,⟨l,k.castSucc_lt_succ.le.trans r⟩,rfl⟩,
        ⟨_,⟨l.trans k.castSucc_lt_succ.le,r⟩,rfl⟩⟩)

private lemma squareCycles_aux_slices {Y Z} (D : Drawing R.nodeGraph)
    (sub : Y ≤ R.nodeGraph) (sub' : Z ≤ R.nodeGraph) (P : GraphPath Y) (Q : GraphPath Z)
    (i j k l) {w} (one : ∀ s ∈ Set.Icc i j, ∀ t ∈ Set.Icc k l, P.vertex s = Q.vertex t →
      P.vertex s = w) {z} (a : z ∈ squareCycles_aux_slice D P i j)
    (b : z ∈ squareCycles_aux_slice D Q k l) : z = D.pos w := by
  refine squareCycles_aux_common D (Graph.induce_le ?_) (Graph.induce_le ?_) ?_
    (squareCycles_aux_part D sub _ _ _ a) (squareCycles_aux_part D sub' _ _ _ b)
  · rintro _ ⟨s,_,rfl⟩
    exact sub.1 (P.mem s)
  · rintro _ ⟨t,_,rfl⟩
    exact sub'.1 (Q.mem t)
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
  exact one s hs t ht e.symm

private lemma squareCycles_aux_split (D : Drawing R.nodeGraph)
    {Y : Graph α (NodeEdge α ι)} (P : GraphPath Y) (i j k) (a : i ≤ j) (b : j ≤ k) :
    squareCycles_aux_slice D P i k = squareCycles_aux_slice D P i j ∪
      squareCycles_aux_slice D P j k := by
  ext z
  simp only [squareCycles_aux_slice,Set.mem_union,Set.mem_image,Set.mem_ofPred,Set.mem_Icc]
  constructor
  · rintro (⟨_,⟨s,⟨l,r⟩,rfl⟩,rfl⟩ | ⟨s,l,r,h⟩)
    · exact (le_total s j).elim (fun e ↦ Or.inl (Or.inl ⟨_,⟨_,⟨l,e⟩,rfl⟩,rfl⟩))
        (fun e ↦ Or.inr (Or.inl ⟨_,⟨_,⟨e,r⟩,rfl⟩,rfl⟩))
    by_cases e : j ≤ s.castSucc
    · exact Or.inr (Or.inr ⟨_,e,r,h⟩)
    exact Or.inl (Or.inr ⟨s,l,by simpa [Fin.le_def, Fin.lt_def] using lt_of_not_ge e,h⟩)
  rintro ((⟨_,⟨s,⟨l,r⟩,rfl⟩,rfl⟩ | ⟨s,l,r,h⟩) | (⟨_,⟨s,⟨l,r⟩,rfl⟩,rfl⟩ | ⟨s,l,r,h⟩))
  · exact Or.inl ⟨_,⟨_,⟨l,r.trans b⟩,rfl⟩,rfl⟩
  · exact Or.inr ⟨s,l,r.trans b,h⟩
  · exact Or.inl ⟨_,⟨_,⟨a.trans l,r⟩,rfl⟩,rfl⟩
  exact Or.inr ⟨s,a.trans l,r,h⟩

private lemma squareCycles_aux_drawSlice {Y} (hD : D.Polygonal) (sub : Y ≤ R.nodeGraph)
    (P : GraphPath Y) (i j) (le : i ≤ j) :
    squareCycles_aux_piece (squareCycles_aux_slice D P i j) (D.pos (P.vertex i)) (D.pos (P.vertex j)) := by
  induction j using Fin.induction with
  | zero =>
    have eq : i = 0 := le_antisymm le (Fin.zero_le _)
    subst i
    have emp : {z | ∃ k : Fin P.length, 0 ≤ k.castSucc ∧ k.succ ≤ 0 ∧ z ∈ D.edge (P.edge k)} = ∅ :=
      Set.eq_empty_of_forall_notMem (by rintro _ ⟨k,_,h,_⟩; exact k.succ_pos.not_ge h)
    simp only [squareCycles_aux_slice,emp,Set.union_empty,Set.Icc_self,Set.image_singleton]
    exact squareCycles_aux_single _
  | succ j ih =>
    rcases le.eq_or_lt with rfl | l
    · have emp : {z | ∃ k : Fin P.length, j.succ ≤ k.castSucc ∧ k.succ ≤ j.succ ∧
          z ∈ D.edge (P.edge k)} = ∅ := Set.eq_empty_of_forall_notMem (by
        rintro _ ⟨k,l,h,_⟩; exact k.castSucc_lt_succ.not_ge (h.trans l))
      simp only [squareCycles_aux_slice,emp,Set.union_empty,Set.Icc_self,Set.image_singleton]
      exact squareCycles_aux_single _
    have a : i ≤ j.castSucc := by simpa [Fin.lt_def,Fin.le_def] using l
    rw [squareCycles_aux_split D P i j.castSucc _ a j.castSucc_lt_succ.le]
    apply squareCycles_aux_combine (ih a)
    · have eq : squareCycles_aux_slice D P j.castSucc j.succ = D.edge (P.edge j) := by
        refine Set.Subset.antisymm ?_ (fun _ h ↦ Or.inr ⟨j,le_rfl,le_rfl,h⟩)
        rintro _ (⟨_,⟨k,hk,rfl⟩,rfl⟩ | ⟨k,l,r,h⟩)
        · simp only [Set.mem_Icc,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at hk
          have e : k = j.castSucc ∨ k = j.succ := by
            simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]; omega
          rcases e with rfl | rfl
          · exact squareCycles_aux_endMem D ((P.follows j).mono sub).inc_left
          exact squareCycles_aux_endMem D ((P.follows j).mono sub).inc_right
        have e : j = k := Fin.ext (le_antisymm l (Nat.le_of_succ_le_succ r))
        exact e.symm ▸ h
      rw [eq]
      exact squareCycles_aux_link hD ((P.follows _).mono sub)
    intro z x y
    exact squareCycles_aux_slices D sub sub P P _ _ _ _ (fun s hs t ht e ↦
      congrArg P.vertex (le_antisymm hs.2 ((P.vertex.injective e).symm ▸ ht.1))) x y

private def squareCycles_aux_reverse {G : Graph α β} (P : GraphPath G) : GraphPath G where
  length := P.length
  vertex := ⟨fun i ↦ P.vertex i.rev,fun _ _ h ↦ by simpa using congrArg Fin.rev (P.vertex.injective h)⟩
  edge := fun i ↦ P.edge i.rev
  mem := fun i ↦ P.mem _
  follows := by
    intro i
    change G.IsLink (P.edge i.rev) (P.vertex i.castSucc.rev) (P.vertex i.succ.rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (P.follows i.rev).symm

-- Split the path between the two boundary links at its first contact with a
-- path from the third link. Any of the three pieces may be a singleton.
private lemma squareCycles_aux_tripod {Y} (hD : D.Polygonal) (sub : Y ≤ R.nodeGraph)
    (con : IsTree Y) {x y w} (hx : x ∈ Y.vertexSet) (hy : y ∈ Y.vertexSet) (hw : w ∈ Y.vertexSet) :
    ∃ P : GraphPath Y, ∃ z A B C, P.first = x ∧ P.last = y ∧
      squareCycles_aux_piece A z (D.pos x) ∧ squareCycles_aux_piece B z (D.pos y) ∧
      squareCycles_aux_piece C z (D.pos w) ∧
      A ∪ B = squareCycles_aux_slice D P 0 (Fin.last P.length) ∧ C ⊆ D.image Y ∧
      A ∩ B ⊆ {z} ∧ (A ∪ B) ∩ C ⊆ {z} := by
  obtain ⟨P,⟨a,b⟩,_⟩ := con.1.2 _ hx _ hy
  obtain ⟨T,⟨c,d⟩,_⟩ := con.1.2 _ hw _ hx
  obtain ⟨i,⟨j,eq⟩,before⟩ := flapsAndNodes_aux_first T P.vertices
    (Set.not_disjoint_iff.mpr ⟨x,⟨Fin.last _,d⟩,⟨0,a⟩⟩)
  have l := squareCycles_aux_rev (squareCycles_aux_drawSlice hD sub P 0 j (Fin.zero_le _))
  have r := squareCycles_aux_drawSlice hD sub P j (Fin.last _) (Fin.le_last _)
  have g := squareCycles_aux_rev (squareCycles_aux_drawSlice hD sub T 0 i (Fin.zero_le _))
  change P.vertex 0 = x at a
  change P.vertex (Fin.last _) = y at b
  change T.vertex 0 = w at c
  rw [a] at l
  rw [b] at r
  rw [c,← eq] at g
  refine ⟨P,_,_,_,_,a,b,l,r,g, (squareCycles_aux_split D P _ j _
    (Fin.zero_le _) (Fin.le_last _)).symm,
    squareCycles_aux_in D T _ _ (fun k _ ↦ T.mem k) (fun k _ _ ↦ (T.follows k).edge_mem),?_,?_⟩
  · rintro _ ⟨e,f⟩
    exact squareCycles_aux_slices D sub sub P P _ _ _ _ (fun s hs t ht h ↦
      congrArg P.vertex (le_antisymm hs.2 ((P.vertex.injective h).symm ▸ ht.1))) e f
  rw [← squareCycles_aux_split D P _ j _ (Fin.zero_le _) (Fin.le_last _)]
  rintro _ ⟨e,f⟩
  refine squareCycles_aux_slices D sub sub P T _ _ _ _ ?_ e f
  intro s _ k hk h
  have ke : k = i := hk.2.eq_or_lt.resolve_right (fun lt ↦ before k lt ⟨s,h⟩)
  exact h.trans ((congrArg T.vertex ke).trans eq.symm)

private def squareCycles_aux_joined {t} (q r : Index t) (l : GridLink t) :=
  (l.q = q ∧ l.q' = r) ∨ (l.q = r ∧ l.q' = q)

private lemma squareCycles_aux_gridne {t} (l : GridLink t) : l.q ≠ l.q' := by
  have h := l.step
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at h
  intro eq
  rw [eq] at h
  omega

private lemma squareCycles_aux_gridinj {t} {l m : GridLink t} {q r}
    (a : squareCycles_aux_joined q r l) (b : squareCycles_aux_joined q r m) : l = m := by
  have i := l.step
  have j := m.step
  obtain ⟨u,v,h⟩ := l
  obtain ⟨w,z,k⟩ := m
  simp only [squareCycles_aux_joined] at a b
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals try rfl
  all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at h k; omega

private lemma squareCycles_aux_diff (M : GridModel R t) {q r} {x}
    (a : x ∈ (M.Y q).vertexSet) (b : x ∈ (M.Y r).vertexSet) : q = r :=
  Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (M.nodeDisjoint ne) a b

private lemma squareCycles_aux_injf (M : GridModel R t) : Function.Injective M.f := by
  intro l m e
  obtain ⟨x,hx,y,hy,h⟩ := M.nodeJoins l
  obtain ⟨u,hu,v,hv,k⟩ := M.nodeJoins m
  rw [e] at h
  apply squareCycles_aux_gridinj (l := l) (q := l.q) (r := l.q') (Or.inl ⟨rfl,rfl⟩)
  rcases h.inc_left.eq_or_eq_of_isLink k with rfl | rfl
  · refine Or.inl ⟨squareCycles_aux_diff M hu hx,?_⟩
    rcases h.inc_right.eq_or_eq_of_isLink k with rfl | rfl
    · exact (squareCycles_aux_gridne l (squareCycles_aux_diff M hx hy)).elim
    exact squareCycles_aux_diff M hv hy
  refine Or.inr ⟨?_,squareCycles_aux_diff M hv hx⟩
  rcases h.inc_right.eq_or_eq_of_isLink k with rfl | rfl
  · exact squareCycles_aux_diff M hu hy
  exact (squareCycles_aux_gridne l (squareCycles_aux_diff M hx hy)).elim

private def squareCycles_aux_gap (D : Drawing R.nodeGraph) (M : GridModel R t) (l) :=
  D.edge (M.f l) \ (⋃ q, D.image (M.Y q))

private lemma squareCycles_aux_gapdis (D : Drawing R.nodeGraph) (M : GridModel R t) {l m}
    (n : l ≠ m) : Disjoint (squareCycles_aux_gap D M l) (squareCycles_aux_gap D M m) := by
  obtain ⟨x,hx,y,hy,h⟩ := M.nodeJoins l
  obtain ⟨_,_,_,_,k⟩ := M.nodeJoins m
  apply Set.disjoint_left.mpr
  intro z a b
  apply a.2
  rcases squareCycles_aux_meets D h k.edge_mem ((squareCycles_aux_injf M).ne n) a.1 b.1 with
    ⟨e,_⟩ | ⟨e,_⟩
  · exact Set.mem_iUnion.mpr ⟨_,Or.inl ⟨_,hx,e.symm⟩⟩
  exact Set.mem_iUnion.mpr ⟨_,Or.inl ⟨_,hy,e.symm⟩⟩

private lemma squareCycles_aux_gapmem (D : Drawing R.nodeGraph) (M : GridModel R t)
    {x y l} (h : R.nodeGraph.IsLink (M.f l) x y) {z} (hz : z ∈ D.edge (M.f l)) :
    z = D.pos x ∨ z = D.pos y ∨ z ∈ squareCycles_aux_gap D M l := by
  refine or_iff_not_imp_left.mpr fun a ↦ or_iff_not_imp_left.mpr fun b ↦ ⟨hz,?_⟩
  intro k
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp k
  have off : M.f l ∉ (M.Y q).edgeSet := by
    intro m
    obtain ⟨u,hu,v,hv,e⟩ := M.nodeJoins l
    have f := (Graph.IsSubgraph.isLink_iff (M.nodeSubgraph q) m).mpr e
    exact squareCycles_aux_gridne l ((squareCycles_aux_diff M hu f.left_mem).trans
      (squareCycles_aux_diff M f.right_mem hv))
  exact edgeInOneSide_aux_interior D (M.nodeSubgraph q) h off
    ⟨hz,fun e ↦ e.elim a b⟩ hq

-- A sequence of distinct grid indices with a chosen joining edge at each step.
-- The intermediate trees contribute their unique paths between successive links.
private structure squareCycles_aux_strip (M : GridModel R t) where
  n : ℤ
  pos : 2 ≤ n
  q : ℤ → Index t
  inj : Set.InjOn q (Set.Icc 0 n)
  l : ℤ → GridLink t
  join : ∀ i, 0 ≤ i → i < n → squareCycles_aux_joined (q i) (q (i+1)) (l i)
  x : ℤ → α
  y : ℤ → α
  fromX : ∀ i, 0 ≤ i → i < n → x i ∈ (M.Y (q i)).vertexSet
  toY : ∀ i, 0 ≤ i → i < n → y i ∈ (M.Y (q (i+1))).vertexSet
  follow : ∀ i, 0 ≤ i → i < n → R.nodeGraph.IsLink (M.f (l i)) (x i) (y i)

local notation "Strip" => squareCycles_aux_strip M

private def squareCycles_aux_mid (D : Drawing R.nodeGraph) (L : Strip) (i : ℤ) : Set Sphere :=
  {z | ∃ P : GraphPath (M.Y (L.q i)), P.first = L.y (i-1) ∧ P.last = L.x i ∧
    z ∈ squareCycles_aux_slice D P 0 (Fin.last _)}

private def squareCycles_aux_line (D : Drawing R.nodeGraph) (L : Strip) (j : ℤ) : Set Sphere :=
  {z | (∃ i, 0 ≤ i ∧ i < j ∧ z ∈ D.edge (M.f (L.l i))) ∨
    ∃ i, 0 < i ∧ i < j ∧ z ∈ squareCycles_aux_mid D L i}

private lemma squareCycles_aux_midSub (D : Drawing R.nodeGraph) (L : Strip) (i) :
    squareCycles_aux_mid D L i ⊆ D.image (M.Y (L.q i)) := by
  rintro _ ⟨P,_,_,h⟩
  exact squareCycles_aux_in D P _ _ (fun k _ ↦ P.mem k) (fun k _ _ ↦ (P.follows k).edge_mem) h

private lemma squareCycles_aux_midPiece (hD : D.Polygonal) (L : Strip) (i)
    (lo : 0 < i) (hi : i < L.n) :
    squareCycles_aux_piece (squareCycles_aux_mid D L i) (D.pos (L.y (i-1))) (D.pos (L.x i)) := by
  have a := L.toY (i-1) (by omega) (by omega)
  rw [sub_add_cancel] at a
  obtain ⟨P,⟨f,l⟩,un⟩ := (M.trees _).1.2 _ a _ (L.fromX i lo.le hi)
  have e : squareCycles_aux_mid D L i = squareCycles_aux_slice D P 0 (Fin.last _) := by
    refine Set.Subset.antisymm ?_ (fun _ h ↦ ⟨P,f,l,h⟩)
    rintro z ⟨T,m,n,h⟩
    exact un T ⟨m,n⟩ ▸ h
  rw [e,← f,← l]
  exact squareCycles_aux_drawSlice hD (M.nodeSubgraph _) P _ _ (Fin.zero_le _)

private lemma squareCycles_aux_linj (L : Strip) :
    Set.InjOn L.l (Set.Ico 0 L.n) := by
  intro i hi j hj e
  have a := L.join i hi.1 hi.2
  have b := L.join j hj.1 hj.2
  rw [e] at a
  simp only [Set.mem_Ico] at hi hj
  rcases a with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases b with ⟨s,u⟩ | ⟨s,u⟩
  all_goals
    have h := L.inj (by constructor <;> omega) (by constructor <;> omega) (l.symm.trans s)
    have g := L.inj (by constructor <;> omega) (by constructor <;> omega) (r.symm.trans u)
    omega

private lemma squareCycles_aux_cell (D : Drawing R.nodeGraph) (M : GridModel R t) {q r z}
    (a : z ∈ D.image (M.Y q)) (b : z ∈ D.image (M.Y r)) : q = r :=
  Classical.byContradiction fun ne ↦ Set.disjoint_left.mp
    (squareCycles_aux_disjoint D (M.nodeSubgraph _) (M.nodeSubgraph _) (M.nodeDisjoint ne)) a b

private lemma squareCycles_aux_fiber (D : Drawing R.nodeGraph) (L : Strip) {j z}
    (hi : j ≤ L.n) (h : z ∈ squareCycles_aux_line D L j) :
    (∃ i, 0 ≤ i ∧ i ≤ j ∧ z ∈ D.image (M.Y (L.q i)) ∧
      (i = 0 → z = D.pos (L.x 0)) ∧ (i = j → z = D.pos (L.y (j-1)))) ∨
    ∃ i, 0 ≤ i ∧ i < j ∧ z ∈ squareCycles_aux_gap D M (L.l i) := by
  rcases h with ⟨i,a,b,h⟩ | ⟨i,a,b,h⟩
  · have k := b.trans_le hi
    rcases squareCycles_aux_gapmem D M (L.follow i a k) h with rfl | rfl | g
    · exact Or.inl ⟨i,a,b.le,Or.inl ⟨_,L.fromX i a k,rfl⟩,by rintro rfl; rfl, by omega⟩
    · exact Or.inl ⟨i+1,by omega,by omega,Or.inl ⟨_,L.toY i a k,rfl⟩,by omega,
        fun e ↦ by rw [← e,add_sub_cancel_right]⟩
    exact Or.inr ⟨i,a,b,g⟩
  exact Or.inl ⟨i,a.le,b.le,squareCycles_aux_midSub D L i h,by omega,by omega⟩

private lemma squareCycles_aux_lineDraw (hD : D.Polygonal) (L : Strip)
    (j : ℤ) (a : 1 ≤ j) (b : j ≤ L.n) :
    squareCycles_aux_piece (squareCycles_aux_line D L j) (D.pos (L.x 0)) (D.pos (L.y (j-1))) := by
  induction j using Int.inductionOn' (b := 1) with
  | pred => omega
  | zero =>
    have eq : squareCycles_aux_line D L 1 = D.edge (M.f (L.l 0)) := by
      refine Set.Subset.antisymm ?_ (fun _ h ↦ Or.inl ⟨0,le_rfl,by decide,h⟩)
      rintro z (⟨i,a,g,h⟩ | ⟨i,a,g,h⟩)
      · rwa [show i = 0 by omega] at h
      omega
    rw [eq,sub_self]
    exact squareCycles_aux_link hD (L.follow 0 le_rfl b)
  | succ j lo' ih =>
    have eq : squareCycles_aux_line D L (j+1) =
        (squareCycles_aux_line D L j ∪ squareCycles_aux_mid D L j) ∪ D.edge (M.f (L.l j)) := by
      ext z
      simp only [squareCycles_aux_line,Set.mem_union,Set.mem_ofPred]
      constructor
      · rintro (⟨i,l,r,h⟩ | ⟨i,l,r,h⟩)
        · rcases (show i ≤ j by omega).eq_or_lt with rfl | g
          · exact Or.inr h
          exact Or.inl (Or.inl (Or.inl ⟨i,l,g,h⟩))
        rcases (show i ≤ j by omega).eq_or_lt with rfl | g
        · exact Or.inl (Or.inr h)
        exact Or.inl (Or.inl (Or.inr ⟨i,l,g,h⟩))
      rintro (((⟨i,l,r,h⟩ | ⟨i,l,r,h⟩) | h) | h)
      · exact Or.inl ⟨i,l,by omega,h⟩
      · exact Or.inr ⟨i,l,by omega,h⟩
      · exact Or.inr ⟨j,by omega,by omega,h⟩
      exact Or.inl ⟨j,by omega,by omega,h⟩
    have lo : 0 ≤ j := by omega
    have hi : j < L.n := by omega
    have inCell {z q} (hz : z ∈ squareCycles_aux_line D L j)
        (hq : z ∈ D.image (M.Y (L.q q))) (l : 0 ≤ q) (g : q ≤ L.n) :
        q ≤ j ∧ (q = j → z = D.pos (L.y (j-1))) := by
      rcases squareCycles_aux_fiber D L hi.le hz with ⟨i,c,d,u,_,k⟩ | ⟨_,_,_,h⟩
      · obtain rfl := L.inj (show i ∈ Set.Icc 0 L.n from ⟨c,d.trans hi.le⟩) ⟨l,g⟩
          (squareCycles_aux_cell D M u hq)
        exact ⟨d,k⟩
      exact (h.2 (Set.mem_iUnion.mpr ⟨_,hq⟩)).elim
    rw [eq,add_sub_cancel_right]
    refine squareCycles_aux_combine (squareCycles_aux_combine (ih lo' hi.le)
      (squareCycles_aux_midPiece hD L j (by omega) hi) ?_) (squareCycles_aux_link hD (L.follow j lo hi)) ?_
    · intro z h k
      exact (inCell h (squareCycles_aux_midSub D L j k) lo hi.le).2 rfl
    intro z h k
    rcases squareCycles_aux_gapmem D M (L.follow j lo hi) k with e | rfl | g
    · exact e
    · have m : D.pos (L.y j) ∈ D.image (M.Y (L.q (j+1))) := Or.inl ⟨_,L.toY j lo hi,rfl⟩
      rcases h with h | h
      · have := (inCell h m (by omega) b).1
        omega
      have ee := squareCycles_aux_cell D M (squareCycles_aux_midSub D L j h) m
      exact ((show j ≠ j+1 by omega) (L.inj ⟨lo,hi.le⟩ ⟨by omega,b⟩ ee)).elim
    rcases h with h | h
    · rcases squareCycles_aux_fiber D L hi.le h with ⟨_,_,_,m,_⟩ | ⟨i,c,d,m⟩
      · exact (g.2 (Set.mem_iUnion.mpr ⟨_,m⟩)).elim
      exact (Set.disjoint_left.mp (squareCycles_aux_gapdis D M
        (show L.l i ≠ L.l j from fun e ↦ d.ne (squareCycles_aux_linj L
          ⟨c,d.trans hi⟩ ⟨lo,hi⟩ e))) m g).elim
    exact (g.2 (Set.mem_iUnion.mpr ⟨_,squareCycles_aux_midSub D L j h⟩)).elim

private lemma squareCycles_aux_right (L : Strip) :
    L.y (L.n-1) ∈ (M.Y (L.q L.n)).vertexSet := by
  have h := L.pos
  simpa using L.toY (L.n-1) (by omega) (by omega)

private def squareCycles_aux_sep (L K : Strip) :=
  ∀ i ∈ Set.Icc 0 L.n, ∀ j ∈ Set.Icc 0 K.n, L.q i = K.q j →
    (i = 0 ∧ j = 0) ∨ (i = L.n ∧ j = K.n)

private lemma squareCycles_aux_dist (L K : Strip) (s : squareCycles_aux_sep L K)
    {i j} (a : 0 ≤ i) (b : i < L.n) (c : 0 ≤ j) (d : j < K.n) :
    L.l i ≠ K.l j := by
  intro e
  have l := L.join i a b
  have k := K.join j c d
  have m := L.pos
  rw [e] at l
  have aux (u v) (hu : u ∈ Set.Icc 0 L.n) (hv : v ∈ Set.Icc 0 K.n) (h : L.q u = K.q v) :=
    s u hu v hv h
  rcases l with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases k with ⟨g,f⟩ | ⟨g,f⟩
  all_goals
    have h := aux _ _ (by constructor <;> omega) (by constructor <;> omega) (l.symm.trans g)
    have q := aux _ _ (by constructor <;> omega) (by constructor <;> omega) (r.symm.trans f)
    omega

private def squareCycles_aux_band (D : Drawing R.nodeGraph) (L : Strip) (A B : Set Sphere) :=
  A ∪ squareCycles_aux_line D L L.n ∪ B

private structure squareCycles_aux_leg (D : Drawing R.nodeGraph) (L : Strip)
    (q r : Index t) (u v : Sphere) (A B : Set Sphere) : Prop where
  start : L.q 0 = q
  finish : L.q L.n = r
  head : squareCycles_aux_piece A u (D.pos (L.x 0))
  tail : squareCycles_aux_piece B v (D.pos (L.y (L.n-1)))
  left : A ⊆ D.image (M.Y q)
  right : B ⊆ D.image (M.Y r)

private lemma squareCycles_aux_fib {L : Strip} {q r u v A B} (h : squareCycles_aux_leg D L q r u v A B)
    {z} (hz : z ∈ squareCycles_aux_band D L A B) :
    (∃ i ∈ Set.Icc 0 L.n, z ∈ D.image (M.Y (L.q i)) ∧ (i = 0 → z ∈ A) ∧ (i = L.n → z ∈ B)) ∨
    ∃ i, 0 ≤ i ∧ i < L.n ∧ z ∈ squareCycles_aux_gap D M (L.l i) := by
  have n := L.pos
  rcases hz with (a | m) | b
  · exact Or.inl ⟨0,⟨le_rfl,by omega⟩,by rw [h.start]; exact h.left a,fun _ ↦ a,by omega⟩
  · rcases squareCycles_aux_fiber D L le_rfl m with ⟨i,c,d,e,f,g⟩ | e
    · exact Or.inl ⟨i,⟨c,d⟩,e,fun l ↦ (f l).symm ▸ (squareCycles_aux_ends h.head).2,
        fun l ↦ (g l).symm ▸ (squareCycles_aux_ends h.tail).2⟩
    exact Or.inr e
  exact Or.inl ⟨L.n,⟨by omega,le_rfl⟩,by rw [h.finish]; exact h.right b,by omega,fun _ ↦ b⟩

private lemma squareCycles_aux_bandArc (hD : D.Polygonal) {L : Strip} {q r u v A B}
    (h : squareCycles_aux_leg D L q r u v A B) :
    Disk.Polygonal (squareCycles_aux_band D L A B) ∧
    squareCycles_aux_arc (squareCycles_aux_band D L A B) u v := by
  have n := L.pos
  have ne : q ≠ r := by
    rw [← h.start,← h.finish]
    exact fun e ↦ (show (0 : ℤ) ≠ L.n by omega) (L.inj ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩ e)
  have first := h.left
  have last := h.right
  rw [← h.start] at first
  rw [← h.finish] at last
  have meet (z) (a : z ∈ A) (b : z ∈ squareCycles_aux_line D L L.n) :
      z = D.pos (L.x 0) := by
    rcases squareCycles_aux_fiber D L le_rfl b with ⟨i,l,k,e,f,_⟩ | ⟨_,_,_,e⟩
    · exact f (L.inj ⟨l,k⟩ ⟨le_rfl,by omega⟩ (squareCycles_aux_cell D M e (first a)))
    exact (e.2 (Set.mem_iUnion.mpr ⟨_,first a⟩)).elim
  have meet' (z) (a : z ∈ A ∪ squareCycles_aux_line D L L.n) (b : z ∈ B) :
      z = D.pos (L.y (L.n-1)) := by
    rcases a with a | a
    · exact (ne (squareCycles_aux_cell D M (h.left a) (h.right b))).elim
    rcases squareCycles_aux_fiber D L le_rfl a with ⟨i,l,k,e,_,g⟩ | ⟨_,_,_,e⟩
    · exact g (L.inj ⟨l,k⟩ ⟨by omega,le_rfl⟩ (squareCycles_aux_cell D M e (last b)))
    exact (e.2 (Set.mem_iUnion.mpr ⟨_,last b⟩)).elim
  have piece := squareCycles_aux_combine
    (squareCycles_aux_combine h.head (squareCycles_aux_lineDraw hD L L.n (by omega) le_rfl) meet)
    (squareCycles_aux_rev h.tail) meet'
  refine ⟨piece.1,piece.2.resolve_right fun e ↦ ne (squareCycles_aux_cell D M
    (h.left (squareCycles_aux_ends h.head).1) (h.right ?_))⟩
  rw [e.1]
  exact (squareCycles_aux_ends h.tail).1

private lemma squareCycles_aux_bandMeet {L K : Strip} {q r u v A B C E}
    (h : squareCycles_aux_leg D L q r u v A B) (g : squareCycles_aux_leg D K q r u v C E)
    (s : squareCycles_aux_sep L K) (a : A ∩ C ⊆ {u}) (b : B ∩ E ⊆ {v}) :
    squareCycles_aux_band D L A B ∩ squareCycles_aux_band D K C E ⊆ {u,v} := by
  rintro z ⟨hz,kz⟩
  rcases squareCycles_aux_fib h hz with ⟨i,hi,ei,l,r⟩ | ⟨i,l,r,e⟩ <;>
    rcases squareCycles_aux_fib g kz with ⟨j,hj,ej,x,y⟩ | ⟨j,x,y,f⟩
  · exact (s _ hi _ hj (squareCycles_aux_cell D M ei ej)).elim
      (fun k ↦ Or.inl (a ⟨l k.1,x k.2⟩)) (fun k ↦ Or.inr (b ⟨r k.1,y k.2⟩))
  · exact (f.2 (Set.mem_iUnion.mpr ⟨_,ei⟩)).elim
  · exact (e.2 (Set.mem_iUnion.mpr ⟨_,ej⟩)).elim
  exact (Set.disjoint_left.mp (squareCycles_aux_gapdis D M (squareCycles_aux_dist L K s l r x y)) e f).elim

private def squareCycles_aux_adj (u v : ℤ × ℤ) :=
  (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1)) ∨
  (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1))

private lemma squareCycles_aux_linkOf {q r : Index t} (h : squareCycles_aux_adj q.val r.val) :
    ∃ l, squareCycles_aux_joined q r l := by
  have e : (r.val = q.val + (1,0) ∨ r.val = q.val + (0,1)) ∨
      (q.val = r.val + (1,0) ∨ q.val = r.val + (0,1)) := by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    unfold squareCycles_aux_adj at h
    omega
  exact e.elim (fun a ↦ ⟨⟨q,r,a⟩,Or.inl ⟨rfl,rfl⟩⟩) (fun a ↦ ⟨⟨r,q,a⟩,Or.inr ⟨rfl,rfl⟩⟩)

private lemma squareCycles_aux_adjOf {q r : Index t} {l} (h : squareCycles_aux_joined q r l) :
    squareCycles_aux_adj q.val r.val := by
  have e := l.step
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at e
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold squareCycles_aux_adj <;> omega

private lemma squareCycles_aux_coords (M : GridModel R t) (n : ℤ) (hn : 2 ≤ n)
    (p : ℤ → ℤ × ℤ) (bound : ∀ i ∈ Set.Icc 0 n, p i ∈ Set.Icc (1,1) (t,t))
    (inj : Set.InjOn p (Set.Icc 0 n))
    (step : ∀ i, 0 ≤ i → i < n → squareCycles_aux_adj (p i) (p (i+1))) :
    ∃ L : squareCycles_aux_strip M, L.n = n ∧ ∀ i ∈ Set.Icc 0 n, (L.q i).val = p i := by
  let q (i) : Index t := if h : i ∈ Set.Icc 0 n then ⟨p i,bound i h⟩
    else ⟨p 0,bound 0 ⟨le_rfl,by omega⟩⟩
  have val (i) (h : i ∈ Set.Icc 0 n) : (q i).val = p i := by simp only [q,dite_eq_left h]
  have ex (i) (a : 0 ≤ i) (b : i < n) :
      ∃ l x y, squareCycles_aux_joined (q i) (q (i+1)) l ∧ x ∈ (M.Y (q i)).vertexSet ∧
        y ∈ (M.Y (q (i+1))).vertexSet ∧ R.nodeGraph.IsLink (M.f l) x y := by
    obtain ⟨l,h⟩ := squareCycles_aux_linkOf (q := q i) (r := q (i+1))
      (by rw [val i ⟨a,b.le⟩, val (i+1) ⟨by omega,by omega⟩]; exact step i a b)
    obtain ⟨x,hx,y,hy,k⟩ := M.nodeJoins l
    rcases h with h | h
    · rw [h.1] at hx
      rw [h.2] at hy
      exact ⟨_,_,_,Or.inl h,hx,hy,k⟩
    rw [h.1] at hx
    rw [h.2] at hy
    exact ⟨_,_,_,Or.inr h,hy,hx,k.symm⟩
  obtain ⟨l,x,_,_⟩ := ex 0 le_rfl (by omega)
  let _ : Nonempty (GridLink t) := ⟨l⟩
  let _ : Nonempty α := ⟨x⟩
  choose! l x y h using ex
  exact ⟨⟨n,hn,q,fun i hi j hj e ↦ inj hi hj ((val i hi).symm.trans
    ((congrArg Subtype.val e).trans (val j hj))),l,fun i a b ↦ (h i a b).1,x,y,
    fun i a b ↦ (h i a b).2.1,fun i a b ↦ (h i a b).2.2.1,fun i a b ↦ (h i a b).2.2.2⟩,rfl,val⟩

private def squareCycles_aux_rim (S : Square) (l : GridLink t) :=
  l.q.val ∈ S.boundary ∧ l.q'.val ∈ S.boundary

private def squareCycles_aux_on (S : Square) (L : Strip) :=
  ∀ i ∈ Set.Icc 0 L.n, (L.q i).val ∈ S.boundary

private lemma squareCycles_aux_rimLink {S} {L : Strip} (h : squareCycles_aux_on S L)
    (i) (a : 0 ≤ i) (b : i < L.n) : squareCycles_aux_rim S (L.l i) := by
  have l := h i ⟨a,b.le⟩
  have r := h (i+1) ⟨by omega,by omega⟩
  rcases L.join i a b with ⟨e,f⟩ | ⟨e,f⟩ <;> unfold squareCycles_aux_rim <;> rw [e,f] <;> tauto

private lemma squareCycles_aux_pair {S : Square} (hS : S.Valid t)
    {q : Index t} (hq : q.val ∈ S.boundary) :
    ∃ a b : ℤ × ℤ, ∀ r : Index t, r.val ∈ S.boundary → squareCycles_aux_adj q.val r.val →
      r.val = a ∨ r.val = b := by
  let a := if q.val.1 = S.i ∨ q.val.1 = S.i+S.s then
    (q.val.1, if q.val.2 = S.j then q.val.2+1 else q.val.2-1)
    else (q.val.1-1,q.val.2)
  let b := if (q.val.1 = S.i ∨ q.val.1 = S.i+S.s) ∧ S.j < q.val.2 ∧ q.val.2 < S.j+S.s
    then (q.val.1,q.val.2+1)
    else (if q.val.1 = S.i+S.s then q.val.1-1 else q.val.1+1,q.val.2)
  refine ⟨a,b,?_⟩
  intro r hr adj
  have := hS.1
  simp only [Square.boundary,Square.points,Square.expand, Set.mem_sdiff,Set.mem_Icc,
    Prod.le_def,squareCycles_aux_adj,Prod.ext_iff] at hq hr adj ⊢
  unfold a b
  split_ifs <;> simp only <;> omega

private lemma squareCycles_aux_degree {S : Square} (hS : S.Valid t) {q : Index t}
    {l k m : GridLink t} (a : squareCycles_aux_rim S l) (b : squareCycles_aux_rim S k)
    (c : squareCycles_aux_rim S m) (i : q = l.q ∨ q = l.q') (j : q = k.q ∨ q = k.q')
    (p : q = m.q ∨ q = m.q') (ne : l ≠ k) : m = l ∨ m = k := by
  have other {l : GridLink t} (a : squareCycles_aux_rim S l) (i : q = l.q ∨ q = l.q') :
      ∃ r, squareCycles_aux_joined q r l ∧ r.val ∈ S.boundary := by
    rcases i with rfl | rfl
    · exact ⟨_,Or.inl ⟨rfl,rfl⟩,a.2⟩
    exact ⟨_,Or.inr ⟨rfl,rfl⟩,a.1⟩
  obtain ⟨x,hx,ax⟩ := other a i
  obtain ⟨y,hy,ay⟩ := other b j
  obtain ⟨z,hz,az⟩ := other c p
  obtain ⟨s,u,f⟩ := squareCycles_aux_pair hS (q := q) (i.elim
    (fun h ↦ h.symm ▸ a.1) (fun h ↦ h.symm ▸ a.2))
  have e : z = x ∨ z = y := by
    have e₁ := f x ax (squareCycles_aux_adjOf hx)
    have e₂ := f y ay (squareCycles_aux_adjOf hy)
    have e₃ := f z az (squareCycles_aux_adjOf hz)
    have diff : x.val ≠ y.val := fun eq ↦ ne
      (squareCycles_aux_gridinj hx ((Subtype.ext eq : x = y).symm ▸ hy))
    simp only [Subtype.ext_iff]
    grind
  rcases e with rfl | rfl
  · exact Or.inl (squareCycles_aux_gridinj hz hx)
  exact Or.inr (squareCycles_aux_gridinj hz hy)

private lemma squareCycles_aux_endEq {S q l x y}
    (hx : M.BoundaryEnd S q l x) (hy : M.BoundaryEnd S q l y) : x = y := by
  obtain ⟨a,ha,b,hb,e⟩ := M.nodeJoins l
  rcases hx.2.2.2.2.eq_or_eq_of_isLink e with rfl | rfl <;>
    rcases hy.2.2.2.2.eq_or_eq_of_isLink e with rfl | rfl
  · rfl
  · exact (squareCycles_aux_gridne l ((squareCycles_aux_diff M ha hx.2.2.2.1).trans
      (squareCycles_aux_diff M hy.2.2.2.1 hb))).elim
  · exact (squareCycles_aux_gridne l ((squareCycles_aux_diff M ha hy.2.2.2.1).trans
      (squareCycles_aux_diff M hx.2.2.2.1 hb))).elim
  rfl

private lemma squareCycles_aux_at {L : Strip} {S} (l : squareCycles_aux_on S L) (i)
    (a : 0 ≤ i) (b : i < L.n) :
    M.BoundaryEnd S (L.q i) (L.l i) (L.x i) ∧
    M.BoundaryEnd S (L.q (i+1)) (L.l i) (L.y i) := by
  obtain ⟨c,d⟩ := squareCycles_aux_rimLink l i a b
  refine ⟨⟨c,d,?_,L.fromX i a b,(L.follow i a b).inc_left⟩,
    ⟨c,d,?_,L.toY i a b,(L.follow i a b).inc_right⟩⟩
  all_goals rcases L.join i a b with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [e,f] <;> simp

private lemma squareCycles_aux_pathSub {Y : Graph α (NodeEdge α ι)} (P : GraphPath Y)
    {Z : Set Sphere} (s : squareCycles_aux_slice D P 0 (Fin.last _) ⊆ Z)
    (i : Fin P.length) : D.edge (P.edge i) ⊆ Z :=
  fun _ hz ↦ s (Or.inr ⟨_,Fin.zero_le _,Fin.le_last _,hz⟩)

private lemma squareCycles_aux_cycleSub {S} {e}
    (D : Drawing R.nodeGraph) (h : e ∈ M.cycleEdges S) :
    D.edge e ⊆ D.image (M.Q S) := by
  have mem : e ∈ R.nodeGraph.edgeSet := by
    rcases h with ⟨l,_,_,rfl⟩ | ⟨q,_,_,_,P,_,_,i,rfl⟩
    · obtain ⟨_,_,_,_,a⟩ := M.nodeJoins l
      exact a.edge_mem
    exact ((P.follows i).mono (M.nodeSubgraph q)).edge_mem
  obtain ⟨x,y,k⟩ := Graph.exists_isLink_of_mem_edgeSet mem
  have a : (M.Q S).IsLink e x y :=
    ⟨⟨h,k⟩,⟨_,h,k.inc_left⟩,⟨_,h,k.inc_right⟩⟩
  exact fun _ z ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨_,a.edge_mem,z⟩)

private lemma squareCycles_aux_rimPath {S q l k} (D : Drawing R.nodeGraph)
    (P : GraphPath (M.Y q)) (ne : l ≠ k) (a : M.BoundaryEnd S q l P.first)
    (b : M.BoundaryEnd S q k P.last) :
    squareCycles_aux_slice D P 0 (Fin.last _) ⊆ D.image (M.Q S) := by
  have edge (i) : D.edge (P.edge i) ⊆ D.image (M.Q S) :=
    squareCycles_aux_cycleSub D (Or.inr ⟨q,l,k,ne,P,a,b,i,rfl⟩)
  rintro _ (⟨_,⟨i,_,rfl⟩,rfl⟩ | ⟨i,_,_,h⟩)
  · cases i using Fin.induction with
    | zero =>
      exact squareCycles_aux_cycleSub D (M := M) (Or.inl ⟨l,a.1,a.2.1,rfl⟩) (squareCycles_aux_endMem D a.2.2.2.2)
    | succ i _ => exact edge i (squareCycles_aux_endMem D ((P.follows i).mono (M.nodeSubgraph q)).inc_right)
  exact edge _ h

private def squareCycles_aux_patch (D : Drawing R.nodeGraph) (M : GridModel R t) (S : Square)
    (Z : Set Sphere) (q : Index t) : Prop :=
  ∀ l x, M.BoundaryEnd S q l x → D.edge (M.f l) ⊆ Z ∧
    ∀ k, l ≠ k → ∀ P : GraphPath (M.Y q), P.first = x → M.BoundaryEnd S q k P.last →
      ∀ i, D.edge (P.edge i) ⊆ Z

private lemma squareCycles_aux_patchAt {S q l k} (hs : S.Valid t) {Z : Set Sphere}
    (P : GraphPath (M.Y q)) (ne : l ≠ k) (a : M.BoundaryEnd S q l P.first)
    (b : M.BoundaryEnd S q k P.last)
    (al : D.edge (M.f l) ⊆ Z) (ak : D.edge (M.f k) ⊆ Z)
    (inP : squareCycles_aux_slice D P 0 (Fin.last _) ⊆ Z) :
    squareCycles_aux_patch D M S Z q := by
  have which {m x} (c : M.BoundaryEnd S q m x) : m = l ∨ m = k :=
    squareCycles_aux_degree hs ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩ ⟨c.1,c.2.1⟩ a.2.2.1 b.2.2.1 c.2.2.1 ne
  intro m x c
  constructor
  · rcases which c with rfl | rfl <;> assumption
  intro n diff T f g
  subst x
  have un := (M.trees q).1.2 _ (T.mem 0) _ (T.mem (Fin.last _))
  have eqT (Y : GraphPath (M.Y q)) (e : Y.first = T.first) (w : Y.last = T.last) :
      T = Y := un.unique ⟨rfl,rfl⟩ ⟨e,w⟩
  rcases which c with e | e <;> rcases which g with w | w <;> subst m n
  · exact (diff rfl).elim
  · rw [eqT P (squareCycles_aux_endEq a c) (squareCycles_aux_endEq b g)]
    exact squareCycles_aux_pathSub P inP
  · have ef : (squareCycles_aux_reverse P).first = P.last := by
      exact congrArg P.vertex (Fin.rev_zero _)
    have el : (squareCycles_aux_reverse P).last = P.first := by
      exact congrArg P.vertex (Fin.rev_last _)
    rw [eqT _ (ef.trans (squareCycles_aux_endEq b c)) (el.trans (squareCycles_aux_endEq a g))]
    exact fun i ↦ squareCycles_aux_pathSub P inP i.rev
  exact (diff rfl).elim

private lemma squareCycles_aux_midEnds {S} {L : Strip} (l : squareCycles_aux_on S L)
    {i} (a : 0 < i) (b : i < L.n) :
    M.BoundaryEnd S (L.q i) (L.l (i-1)) (L.y (i-1)) ∧
    M.BoundaryEnd S (L.q i) (L.l i) (L.x i) ∧ L.l (i-1) ≠ L.l i := by
  have h := (squareCycles_aux_at l (i-1) (by omega) (by omega)).2
  rw [sub_add_cancel] at h
  exact ⟨h,(squareCycles_aux_at l i a.le b).1,fun e ↦ (show i-1 ≠ i by omega)
    (squareCycles_aux_linj L ⟨by omega,by omega⟩ ⟨a.le,b⟩ e)⟩

private lemma squareCycles_aux_lineSub {S} {L : Strip} (D : Drawing R.nodeGraph)
    (l : squareCycles_aux_on S L) : squareCycles_aux_line D L L.n ⊆ D.image (M.Q S) := by
  rintro z (⟨i,a,b,h⟩ | ⟨i,a,b,P,e,f,h⟩)
  · obtain ⟨u,v⟩ := squareCycles_aux_rimLink l i a b
    exact squareCycles_aux_cycleSub D (M := M) (Or.inl ⟨_,u,v,rfl⟩) h
  obtain ⟨u,v,ne⟩ := squareCycles_aux_midEnds l a b
  exact squareCycles_aux_rimPath D P ne (e.symm ▸ u) (f.symm ▸ v) h

private lemma squareCycles_aux_midPatch {S} {L : Strip} (hs : S.Valid t)
    (l : squareCycles_aux_on S L) {Z : Set Sphere} (sub : squareCycles_aux_line D L L.n ⊆ Z)
    (i) (a : 0 < i) (b : i < L.n) : squareCycles_aux_patch D M S Z (L.q i) := by
  obtain ⟨u,v,ne⟩ := squareCycles_aux_midEnds l a b
  obtain ⟨P,⟨e,f⟩,_⟩ := (M.trees _).1.2 _ u.2.2.2.1 _ v.2.2.2.1
  exact squareCycles_aux_patchAt hs P ne (e.symm ▸ u) (f.symm ▸ v)
    (fun _ h ↦ sub (Or.inl ⟨i-1,by omega,by omega,h⟩)) (fun _ h ↦ sub (Or.inl ⟨i,a.le,b,h⟩))
    (fun _ h ↦ sub (Or.inr ⟨i,a,b,P,e,f,h⟩))

private lemma squareCycles_aux_cover {S} {Z : Set Sphere}
    (hits : ∀ q : Index t, q.val ∈ S.boundary → squareCycles_aux_patch D M S Z q) :
    D.image (M.Q S) ⊆ Z := by
  have all {e} (he : e ∈ M.cycleEdges S) : D.edge e ⊆ Z := by
    rcases he with ⟨l,a,b,rfl⟩ | ⟨q,l,k,ne,P,a,b,i,rfl⟩
    · obtain ⟨x,hx,_,_,h⟩ := M.nodeJoins l
      exact (hits _ a l x ⟨a,b,Or.inl rfl,hx,h.inc_left⟩).1
    have hq : q.val ∈ S.boundary :=
      a.2.2.1.elim (fun e ↦ e.symm ▸ a.1) (fun e ↦ e.symm ▸ a.2.1)
    exact (hits q hq l _ a).2 k ne P rfl b i
  refine Set.union_subset ?_ (Set.iUnion₂_subset (fun e he ↦ all ?_))
  · rintro _ ⟨_,⟨_,h,k⟩,rfl⟩
    exact all h (squareCycles_aux_endMem D k)
  obtain ⟨_,_,k⟩ := Graph.exists_isLink_of_mem_edgeSet he
  exact k.1.1

private lemma squareCycles_aux_pre {A x y} (h : squareCycles_aux_piece A x y) : IsPreconnected A := by
  rcases h.2 with ⟨p,_,rfl⟩ | ⟨_,rfl⟩
  · exact isPreconnected_range p.continuous
  exact isPreconnected_singleton

private lemma squareCycles_aux_treePre (hD : D.Polygonal) (M : GridModel R t) (q) :
    IsPreconnected (D.image (M.Y q)) := by
  obtain ⟨x,hx⟩ := (M.trees q).1.1
  have go (y) (hy : y ∈ (M.Y q).vertexSet) :
      ∃ T ⊆ D.image (M.Y q), D.pos x ∈ T ∧ D.pos y ∈ T ∧ IsPreconnected T := by
    obtain ⟨P,⟨a,b⟩,_⟩ := (M.trees q).1.2 _ hx _ hy
    have p := squareCycles_aux_drawSlice hD (M.nodeSubgraph q) P 0 (Fin.last _) (Fin.zero_le _)
    obtain ⟨l,r⟩ := squareCycles_aux_ends p
    rw [← a,← b]
    exact ⟨_,squareCycles_aux_in D P _ _ (fun i _ ↦ P.mem _) (fun i _ _ ↦ (P.follows i).edge_mem),
      l,r,squareCycles_aux_pre p⟩
  apply isPreconnected_of_forall (D.pos x)
  rintro z (⟨y,h,rfl⟩ | h)
  · exact go _ h
  obtain ⟨e,he,hz⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨y,w,l⟩ := Graph.exists_isLink_of_mem_edgeSet he
  obtain ⟨T,sub,a,b,p⟩ := go y l.left_mem
  have q' := squareCycles_aux_link hD (l.mono (M.nodeSubgraph q))
  exact ⟨T ∪ D.edge e,Set.union_subset sub (fun _ h ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨e,he,h⟩)),
    Or.inl a,Or.inr hz,p.union _ b (squareCycles_aux_ends q').1 (squareCycles_aux_pre q')⟩

private def squareCycles_aux_connected (t : ℤ) (U : Set (ℤ × ℤ)) :=
  ∃ q : Index t, q.val ∈ U ∧ ∀ F : Index t → Prop, F q →
    (∀ i j : Index t, i.val ∈ U → j.val ∈ U → squareCycles_aux_adj i.val j.val → F i → F j) →
    ∀ i : Index t, i.val ∈ U → F i

private lemma squareCycles_aux_region (hD : D.Polygonal) (M : GridModel R t) {U}
    (h : squareCycles_aux_connected t U) : IsConnected (M.region D U) := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨x,hx⟩ := (M.trees q).1.1
  have hx' := squareCycles_aux_treePoint D M hq hx
  let V := M.region D U
  let C := connectedComponentIn V (D.pos x)
  have tree (i : Index t) (a : i.val ∈ U) : D.image (M.Y i) ⊆ V :=
    fun _ hz ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨i,a,hz⟩)
  have carry {T : Set Sphere} (p : IsPreconnected T) (s : T ⊆ V) {z} (hz : z ∈ T) (k : z ∈ C) :
      T ⊆ C := by
    unfold C
    rw [connectedComponentIn_eq k]
    exact p.subset_connectedComponentIn hz s
  have link (l : GridLink t) (a : l.q.val ∈ U) (b : l.q'.val ∈ U) :
      (D.image (M.Y l.q) ⊆ C ∨ D.image (M.Y l.q') ⊆ C) →
      D.edge (M.f l) ⊆ C ∧ D.image (M.Y l.q) ⊆ C ∧ D.image (M.Y l.q') ⊆ C := by
    obtain ⟨y,hy,z,hz,k⟩ := M.nodeJoins l
    have p := squareCycles_aux_link hD k
    have e : D.edge (M.f l) ⊆ V := fun _ h ↦ Or.inr (Set.mem_iUnion₂.mpr
      ⟨l,a,Set.mem_iUnion.mpr ⟨b,h⟩⟩)
    have l₁ : D.pos y ∈ D.image (M.Y l.q) := Or.inl ⟨_,hy,rfl⟩
    have l₂ : D.pos z ∈ D.image (M.Y l.q') := Or.inl ⟨_,hz,rfl⟩
    obtain ⟨i,j⟩ := squareCycles_aux_ends p
    intro g
    have both := g.elim (fun h ↦ carry (squareCycles_aux_pre p) e i (h l₁))
      (fun h ↦ carry (squareCycles_aux_pre p) e j (h l₂))
    exact ⟨both,carry (squareCycles_aux_treePre hD _ _) (tree _ a) l₁ (both i),
      carry (squareCycles_aux_treePre hD _ _) (tree _ b) l₂ (both j)⟩
  have all : ∀ i : Index t, i.val ∈ U → D.image (M.Y i) ⊆ C := by
    refine h _ ((squareCycles_aux_treePre hD M q).subset_connectedComponentIn
      (Or.inl ⟨x,hx,rfl⟩) (tree _ hq)) ?_
    intro i j a b step sub
    obtain ⟨l,e⟩ := squareCycles_aux_linkOf step
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (link l a b (Or.inl sub)).2.2
    exact (link l b a (Or.inr sub)).2.1
  have eq : V = C := by
    refine Set.Subset.antisymm (Set.union_subset (Set.iUnion₂_subset all)
      (Set.iUnion₂_subset fun l a ↦ Set.iUnion_subset fun b ↦ (link l a b (Or.inl (all _ a))).1))
      (connectedComponentIn_subset _ _)
  exact ⟨⟨_,hx'⟩,show IsPreconnected V by rw [eq]; exact isPreconnected_connectedComponentIn⟩

private lemma squareCycles_aux_spread (F : ℤ × ℤ → Prop) (U : Set (ℤ × ℤ))
    (step : ∀ x y, x ∈ U → y ∈ U → squareCycles_aux_adj x y → F x → F y)
    (a b c d : ℤ) (fa : F (a,b))
    (row : ∀ i ∈ Set.uIcc a c, (i,b) ∈ U)
    (col : ∀ j ∈ Set.uIcc b d, (c,j) ∈ U) : F (c,d) := by
  have along (f : ℤ → ℤ × ℤ) (m n : ℤ)
      (adj : ∀ i j, i+1 = j ∨ j+1 = i → squareCycles_aux_adj (f i) (f j))
      (h : F (f m)) (mem : ∀ i ∈ Set.uIcc m n, f i ∈ U) : F (f n) := by
    suffices ∀ i ∈ Set.uIcc m n, F (f i) from this n Set.right_mem_uIcc
    intro i hi
    induction i using Int.inductionOn' (b := m) with
    | zero => exact h
    | succ i l ih =>
      have a : i ∈ Set.uIcc m n := by
        simp only [Set.mem_uIcc] at hi ⊢; omega
      exact step _ _ (mem _ a) (mem _ hi) (adj _ _ (Or.inl rfl)) (ih a)
    | pred i l ih =>
      have a : i ∈ Set.uIcc m n := by
        simp only [Set.mem_uIcc] at hi ⊢; omega
      exact step _ _ (mem _ a) (mem _ hi) (adj _ _ (Or.inr (by omega))) (ih a)
  exact along (fun j ↦ (c,j)) b d (fun _ _ h ↦ Or.inl ⟨rfl,h.symm.imp Eq.symm Eq.symm⟩)
    (along (fun i ↦ (i,b)) a c (fun _ _ h ↦ Or.inr ⟨rfl,h.symm.imp Eq.symm Eq.symm⟩) fa row) col

private lemma squareCycles_aux_connect {U : Set (ℤ × ℤ)} (t : ℤ)
    {a b : ℤ} (mem : (a,b) ∈ Set.Icc (1,1) (t,t) ∩ U)
    (paths : ∀ c d, (c,d) ∈ Set.Icc (1,1) (t,t) ∩ U →
      ((∀ i ∈ Set.uIcc a c, (i,b) ∈ U) ∧ ∀ j ∈ Set.uIcc b d, (c,j) ∈ U) ∨
      ((∀ i ∈ Set.uIcc a c, (i,d) ∈ U) ∧ ∀ j ∈ Set.uIcc b d, (a,j) ∈ U)) :
    squareCycles_aux_connected t U := by
  refine ⟨⟨_,mem.1⟩,mem.2,?_⟩
  rintro F h step ⟨⟨c,d⟩,hc⟩ hd
  let T := Set.Icc (1,1) (t,t) ∩ U
  let P (z : ℤ × ℤ) := ∃ hz : z ∈ Set.Icc (1,1) (t,t), F ⟨z,hz⟩
  have go (x y) (hx : x ∈ T) (hy : y ∈ T) (e : squareCycles_aux_adj x y) (f : P x) : P y :=
    ⟨hy.1,step ⟨_,hx.1⟩ ⟨_,hy.1⟩ hx.2 hy.2 e f.choose_spec⟩
  have f : P (a,b) := ⟨_,h⟩
  have ma := mem.1
  have md : (c,d) ∈ Set.Icc (1,1) (t,t) := hc
  simp only [Set.mem_Icc,Prod.le_def] at ma md
  suffices P (c,d) from this.choose_spec
  rcases paths c d ⟨hc,hd⟩ with ⟨r,s⟩ | ⟨r,s⟩
  · refine squareCycles_aux_spread P T go a b c d f (fun i hi ↦ ⟨?_,r i hi⟩)
      (fun i hi ↦ ⟨?_,s i hi⟩) <;>
      simp only [Set.mem_uIcc,Set.mem_Icc,Prod.le_def] at hi ⊢ <;> omega
  let swap (z : ℤ × ℤ) := z.swap
  apply squareCycles_aux_spread (P ∘ swap) (swap ⁻¹' T) _ b a d c f
  · intro j hj
    exact ⟨by simp only [swap,Prod.swap_prod_mk,Set.mem_Icc,Prod.le_def];
              simp only [Set.mem_uIcc] at hj; omega,s j hj⟩
  · intro i hi
    exact ⟨by simp only [swap,Prod.swap_prod_mk,Set.mem_Icc,Prod.le_def];
              simp only [Set.mem_uIcc] at hi; omega,r i hi⟩
  intro x y hx hy e
  exact go _ _ hx hy (by simp only [swap,squareCycles_aux_adj,Prod.fst_swap,Prod.snd_swap] at e ⊢; tauto)

private lemma squareCycles_aux_regions (hD : D.Polygonal) (M : GridModel R t)
    (S : Square) (hs : S.Valid t) :
    IsConnected (M.region D (S.expand (-1)).points) ∧ IsConnected (M.region D S.pointsᶜ) := by
  have s := hs.1
  have a := hs.2 (show (S.i,S.j) ∈ S.points by simp [Square.points,Prod.le_def]; omega)
  have b := hs.2 (show (S.i+S.s,S.j+S.s) ∈ S.points by simp [Square.points,Prod.le_def]; omega)
  simp only [Set.mem_Icc,Prod.le_def] at a b
  constructor <;> apply squareCycles_aux_region hD
  · refine squareCycles_aux_connect t (a := S.i+1) (b := S.j+1) ?_ ?_
    · simp only [Set.mem_inter_iff,Square.expand,Square.points,Set.mem_Icc,Prod.le_def]; omega
    intro c d h
    left
    constructor <;> intro i hi <;>
      simp only [Set.mem_inter_iff,Square.expand,Square.points,Set.mem_uIcc,Set.mem_Icc,Prod.le_def] at h hi ⊢ <;>
      omega
  refine squareCycles_aux_connect t (a := 1) (b := 1) ?_ ?_
  · simp only [Set.mem_inter_iff,Set.mem_compl_iff,Square.points,Set.mem_Icc,Prod.le_def]; omega
  intro c d h
  simp only [Set.mem_inter_iff,Set.mem_compl_iff,Square.points,Set.mem_Icc,Prod.le_def] at h
  by_cases e : S.i ≤ c ∧ c ≤ S.i+S.s
  · right
    constructor <;> intro i hi <;> simp only [Set.mem_compl_iff,Square.points,Set.mem_Icc,Prod.le_def] <;> omega
  left
  constructor <;> intro i hi <;> simp only [Set.mem_compl_iff,Square.points,Set.mem_Icc,Prod.le_def] <;> omega

private lemma squareCycles_aux_avoid {L : Strip} {q r u v A B}
    (h : squareCycles_aux_leg D L q r u v A B) {p : Index t}
    (avoid : ∀ i ∈ Set.Icc 0 L.n, L.q i ≠ p) :
    Disjoint (D.image (M.Y p)) (squareCycles_aux_band D L A B) := by
  apply Set.disjoint_left.mpr
  intro z hz k
  rcases squareCycles_aux_fib h k with ⟨i,a,b,_⟩ | ⟨_,_,_,g⟩
  · exact avoid i a (squareCycles_aux_cell D M b hz)
  exact g.2 (Set.mem_iUnion.mpr ⟨_,hz⟩)

private lemma squareCycles_aux_noLink {L : Strip} {q r u v A B}
    (h : squareCycles_aux_leg D L q r u v A B) {l : GridLink t}
    (avoid : ∀ i ∈ Set.Icc 0 L.n, L.q i ≠ l.q)
    (avoid' : ∀ i ∈ Set.Icc 0 L.n, L.q i ≠ l.q') :
    Disjoint (D.edge (M.f l)) (squareCycles_aux_band D L A B) := by
  obtain ⟨x,hx,y,hy,e⟩ := M.nodeJoins l
  apply Set.disjoint_left.mpr
  intro z hz k
  rcases squareCycles_aux_gapmem D M e hz with rfl | rfl | g
  · exact Set.disjoint_left.mp (squareCycles_aux_avoid h avoid) (Or.inl ⟨_,hx,rfl⟩) k
  · exact Set.disjoint_left.mp (squareCycles_aux_avoid h avoid') (Or.inl ⟨_,hy,rfl⟩) k
  rcases squareCycles_aux_fib h k with ⟨_,_,b,_⟩ | ⟨i,a,b,f⟩
  · exact g.2 (Set.mem_iUnion.mpr ⟨_,b⟩)
  have ne : l ≠ L.l i := by
    intro eq
    subst l
    rcases L.join i a b with e | e
    · exact avoid i ⟨a,b.le⟩ e.1.symm
    exact avoid' i ⟨a,b.le⟩ e.2.symm
  exact Set.disjoint_left.mp (squareCycles_aux_gapdis D M ne) g f

private lemma squareCycles_aux_misses {L : Strip} {q r u v A B U}
    (h : squareCycles_aux_leg D L q r u v A B)
    (avoid : ∀ i ∈ Set.Icc 0 L.n, (L.q i).val ∉ U) :
    Disjoint (M.region D U) (squareCycles_aux_band D L A B) := by
  have skip (p : Index t) (hp : p.val ∈ U) (i) (hi : i ∈ Set.Icc 0 L.n) : L.q i ≠ p :=
    fun e ↦ avoid i hi (by rwa [e])
  apply Set.disjoint_left.mpr
  rintro z (a | a) k
  · obtain ⟨p,hp,m⟩ := Set.mem_iUnion₂.mp a
    exact Set.disjoint_left.mp (squareCycles_aux_avoid h (skip p hp)) m k
  obtain ⟨l,c,m⟩ := Set.mem_iUnion₂.mp a
  obtain ⟨b,x⟩ := Set.mem_iUnion.mp m
  exact Set.disjoint_left.mp (squareCycles_aux_noLink h (skip _ c) (skip _ b)) x k

private lemma squareCycles_aux_contactAt (hD : D.Polygonal) {L K J : Strip}
    {q r u v A B C E F H U}
    (_h : squareCycles_aux_leg D L q r u v A B)
    (k : squareCycles_aux_leg D K q r u v C E)
    (j : squareCycles_aux_leg D J q r u v F H)
    (i : ℤ) (a : 0 ≤ i) (b : i < L.n) (o : Index t) (mem : o.val ∈ U)
    (step : squareCycles_aux_adj (L.q i).val o.val)
    (skip : ∀ s ∈ Set.Icc 0 K.n, K.q s ≠ L.q i ∧ K.q s ≠ o)
    (skip' : ∀ s ∈ Set.Icc 0 J.n, J.q s ≠ L.q i ∧ J.q s ≠ o) :
    squareCycles_aux_contact (M.region D U) (squareCycles_aux_band D K C E)
      (squareCycles_aux_band D J F H) (squareCycles_aux_band D L A B) := by
  obtain ⟨l,e⟩ := squareCycles_aux_linkOf step
  let T := D.image (M.Y (L.q i)) ∪ D.edge (M.f l)
  have avoid {P : Strip} {V W} (leg : squareCycles_aux_leg D P q r u v V W)
      (f : ∀ s ∈ Set.Icc 0 P.n, P.q s ≠ L.q i ∧ P.q s ≠ o) :
      Disjoint T (squareCycles_aux_band D P V W) := by
    have x := fun s hs ↦ (f s hs).1
    have y := fun s hs ↦ (f s hs).2
    refine Set.disjoint_union_left.mpr ⟨squareCycles_aux_avoid leg x,?_⟩
    apply squareCycles_aux_noLink leg <;>
      rcases e with ⟨c,d⟩ | ⟨c,d⟩ <;> first | rwa [c] | rwa [d]
  have ends : ∃ x ∈ (M.Y (L.q i)).vertexSet, ∃ y ∈ (M.Y o).vertexSet, R.nodeGraph.IsLink (M.f l) x y := by
    obtain ⟨x,hx,y,hy,g⟩ := M.nodeJoins l
    rcases e with ⟨c,d⟩ | ⟨c,d⟩ <;> rw [c] at hx <;> rw [d] at hy
    · exact ⟨_,hx,_,hy,g⟩
    exact ⟨_,hy,_,hx,g.symm⟩
  obtain ⟨x,hx,y,hy,g⟩ := ends
  refine ⟨T,(squareCycles_aux_treePre hD M _).union (D.pos x) (Or.inl ⟨_,hx,rfl⟩)
    (squareCycles_aux_endMem D g.inc_left) (squareCycles_aux_pre (squareCycles_aux_link hD g)),
    ⟨_,Or.inr (squareCycles_aux_endMem D g.inc_right),squareCycles_aux_treePoint D M mem hy⟩,
    ⟨D.pos (L.x i),Or.inl (Or.inl ⟨_,L.fromX i a b,rfl⟩),?_⟩,
    Set.disjoint_union_right.mpr ⟨avoid k skip,avoid j skip'⟩⟩
  exact Or.inl (Or.inr (Or.inl ⟨i,a,b,squareCycles_aux_endMem D (L.follow i a b).inc_left⟩))

private def squareCycles_aux_port (S : Square) (L : Strip) :=
  ∃ i, 0 < i ∧ i < L.n ∧ ∃ o : Index t, o.val ∉ S.points ∧ squareCycles_aux_adj (L.q i).val o.val

-- Two routes around the rim and the transverse route through the interior.
-- They share the first and last trees and have no other tree in common.
private structure squareCycles_aux_lanes (M : GridModel R t) (S : Square) where
  L : squareCycles_aux_strip M
  K : squareCycles_aux_strip M
  J : squareCycles_aux_strip M
  a : K.q 0 = L.q 0
  b : K.q K.n = L.q L.n
  c : J.q 0 = L.q 0
  d : J.q J.n = L.q L.n
  lk : squareCycles_aux_sep L K
  jl : squareCycles_aux_sep J L
  jk : squareCycles_aux_sep J K
  left : squareCycles_aux_on S L
  right : squareCycles_aux_on S K
  mid : ∀ i, 0 < i → i < J.n → (J.q i).val ∈ (S.expand (-1)).points
  cover : ∀ q : Index t, q.val ∈ S.boundary →
    (∃ i ∈ Set.Icc 0 L.n, L.q i = q) ∨ (∃ i ∈ Set.Icc 0 K.n, K.q i = q)
  portL : squareCycles_aux_port S L
  portK : squareCycles_aux_port S K

private def squareCycles_aux_left (S : Square) (i : ℤ) :=
  if i = 0 then (S.i,S.j+1) else if i ≤ S.s+1 then (S.i+i-1,S.j) else (S.i+S.s,S.j+1)

private def squareCycles_aux_rightward (S : Square) (i : ℤ) :=
  if i ≤ S.s-1 then (S.i,S.j+1+i) else if i ≤ 2*S.s-1 then (S.i+i-S.s+1,S.j+S.s)
  else (S.i+S.s,S.j+3*S.s-1-i)

private lemma squareCycles_aux_lanesExist (M : GridModel R t) (S : Square) (h : S.Valid t) :
    Nonempty (squareCycles_aux_lanes M S) := by
  have s := h.1
  have a := h.2 (show (S.i,S.j) ∈ S.points by simp [Square.points,Prod.le_def]; omega)
  have b := h.2 (show (S.i+S.s,S.j+S.s) ∈ S.points by simp [Square.points,Prod.le_def]; omega)
  simp only [Set.mem_Icc,Prod.le_def] at a b
  have left (i) (hi : i ∈ Set.Icc 0 (S.s+2)) : squareCycles_aux_left S i ∈ S.boundary := by
    simp only [Set.mem_Icc,Square.boundary,Square.expand,Square.points,Set.mem_sdiff,Prod.le_def,
      squareCycles_aux_left] at hi ⊢
    split_ifs <;> simp only <;> omega
  have right (i) (hi : i ∈ Set.Icc 0 (3*S.s-2)) : squareCycles_aux_rightward S i ∈ S.boundary := by
    simp only [Set.mem_Icc,Square.boundary,Square.expand,Square.points,Set.mem_sdiff,Prod.le_def,
      squareCycles_aux_rightward] at hi ⊢
    split_ifs <;> simp only <;> omega
  have bound {z} (m : z ∈ S.boundary) : z ∈ Set.Icc (1,1) (t,t) := by
    have := h.2 m.1
    simp only [Set.mem_Icc,Prod.le_def] at this ⊢
    omega
  obtain ⟨L,n,l⟩ := squareCycles_aux_coords M (S.s+2) (by omega) (squareCycles_aux_left S)
    (fun i hi ↦ bound (left i hi))
    (by intro i hi j hj e; simp only [Set.mem_Icc,squareCycles_aux_left,Prod.ext_iff] at hi hj e
        split_ifs at e <;> simp only at e <;> omega)
    (by intro i f g; simp only [squareCycles_aux_left,squareCycles_aux_adj]
        split_ifs <;> simp only [true_and,and_true,true_or,or_true] <;> omega)
  obtain ⟨K,m,k⟩ := squareCycles_aux_coords M (3*S.s-2) (by omega) (squareCycles_aux_rightward S)
    (fun i hi ↦ bound (right i hi))
    (by intro i hi j hj e; simp only [Set.mem_Icc,squareCycles_aux_rightward,Prod.ext_iff] at hi hj e
        split_ifs at e <;> simp only at e <;> omega)
    (by intro i f g; simp only [squareCycles_aux_rightward,squareCycles_aux_adj]
        split_ifs <;> simp only [true_and] <;> omega)
  obtain ⟨J,w,j⟩ := squareCycles_aux_coords M S.s s (fun i ↦ (S.i+i,S.j+1))
    (by simp only [Set.mem_Icc,Prod.le_def]; intro i hi; omega)
    (by intro i _ z _ e; simp at e; exact e)
    (by simp [squareCycles_aux_adj]; intros; omega)
  have f : squareCycles_aux_on S L := by
    intro i hi
    rw [n] at hi
    rw [l i hi]
    exact left i hi
  have g : squareCycles_aux_on S K := by
    intro i hi
    rw [m] at hi
    rw [k i hi]
    exact right i hi
  have mid (i) (lo : 0 < i) (hi : i < J.n) : (J.q i).val ∈ (S.expand (-1)).points := by
    rw [j i ⟨by omega,by omega⟩]
    simp only [Square.expand,Square.points,Set.mem_Icc,Prod.le_def]; omega
  have l₀ : (L.q 0).val = (S.i,S.j+1) := by rw [l _ ⟨le_rfl,by omega⟩]; simp [squareCycles_aux_left]
  have l₁ : (L.q L.n).val = (S.i+S.s,S.j+1) := by
    rw [l _ ⟨by omega,by omega⟩]
    simp [squareCycles_aux_left,show L.n ≠ 0 by omega,show ¬L.n ≤ S.s+1 by omega]
  have k₀ : (K.q 0).val = (S.i,S.j+1) := by
    rw [k _ ⟨le_rfl,by omega⟩]; simp only [squareCycles_aux_rightward,ite_eq_left (show 0 ≤ S.s-1 by omega),add_zero]
  have k₁ : (K.q K.n).val = (S.i+S.s,S.j+1) := by
    rw [k _ ⟨by omega,by omega⟩]
    simp only [squareCycles_aux_rightward,Prod.ext_iff]
    split_ifs <;> simp only [true_and] <;> omega
  have jl : J.q 0 = L.q 0 := Subtype.ext (by rw [j _ ⟨le_rfl,by omega⟩,l₀]; simp)
  have jl' : J.q J.n = L.q L.n := Subtype.ext (by rw [j _ ⟨by omega,by omega⟩,l₁,w])
  have kl : K.q 0 = L.q 0 := Subtype.ext (k₀.trans l₀.symm)
  have kl' : K.q K.n = L.q L.n := Subtype.ext (k₁.trans l₁.symm)
  have sep (X : squareCycles_aux_strip M) (o : squareCycles_aux_on S X)
      (p : J.q 0 = X.q 0) (r : J.q J.n = X.q X.n) : squareCycles_aux_sep J X := by
    intro i hi u hu e
    rcases hi.1.eq_or_lt with z | z
    · subst i
      exact Or.inl ⟨rfl,X.inj hu ⟨le_rfl,le_trans hu.1 hu.2⟩ (e.symm.trans p)⟩
    rcases hi.2.eq_or_lt with t | t
    · subst i
      exact Or.inr ⟨rfl,X.inj hu ⟨le_trans hu.1 hu.2,le_rfl⟩ (e.symm.trans r)⟩
    exact ((o u hu).2 (e ▸ mid i z t)).elim
  refine ⟨⟨L,K,J,kl,kl',jl,jl',?_,sep L f jl jl',sep K g (jl.trans kl.symm) (jl'.trans kl'.symm),
    f,g,mid,?_,?_,?_⟩⟩
  · intro i hi u hu e
    rw [n] at hi
    rw [m] at hu
    have eq := (l i hi).symm.trans ((congrArg Subtype.val e).trans (k u hu))
    simp only [Set.mem_Icc,squareCycles_aux_left,squareCycles_aux_rightward,Prod.ext_iff] at hi hu eq
    split_ifs at eq <;> simp only at eq <;> omega
  · intro q hq
    simp only [Set.mem_sdiff,Square.boundary,Square.expand,Square.points,Set.mem_Icc,Prod.le_def] at hq
    rw [n,m]
    by_cases e : q.val.2 = S.j
    · have hi : q.val.1-S.i+1 ∈ Set.Icc 0 (S.s+2) := ⟨by omega,by omega⟩
      refine Or.inl ⟨_,hi,Subtype.ext ((l _ hi).trans ?_)⟩
      simp only [squareCycles_aux_left,Prod.ext_iff]; split_ifs <;> simp only <;> omega
    right
    let i := if q.val.1 = S.i then q.val.2-S.j-1 else if q.val.2 = S.j+S.s then
      q.val.1-S.i+S.s-1 else S.j+3*S.s-1-q.val.2
    have hi : i ∈ Set.Icc 0 (3*S.s-2) := by unfold i; split_ifs <;> constructor <;> omega
    refine ⟨_,hi,Subtype.ext ((k _ hi).trans ?_)⟩
    simp only [squareCycles_aux_rightward,i,Prod.ext_iff]; split_ifs <;> simp only <;> omega
  · refine ⟨2,by omega,by omega,⟨(S.i+1,S.j-1),by simp [Prod.le_def]; omega⟩,
      by simp [Square.points,Prod.le_def],?_⟩
    rw [l 2 ⟨by omega,by omega⟩]
    simp [squareCycles_aux_adj,squareCycles_aux_left,show 2 ≤ S.s+1 by omega]; omega
  refine ⟨S.s,by omega,by omega,⟨(S.i+1,S.j+S.s+1),by simp [Prod.le_def]; omega⟩,
    by simp [Square.points,Prod.le_def],?_⟩
  rw [k S.s ⟨by omega,by omega⟩]
  simp only [squareCycles_aux_adj,squareCycles_aux_rightward]; split_ifs <;> simp only [and_true,or_true] <;> omega

private lemma squareCycles_aux_root (hD : D.Polygonal) {S q l k x y w}
    (hs : S.Valid t) (ne : l ≠ k) (a : M.BoundaryEnd S q l x) (b : M.BoundaryEnd S q k y)
    (c : w ∈ (M.Y q).vertexSet) :
    ∃ u A B C, squareCycles_aux_piece A u (D.pos x) ∧ squareCycles_aux_piece B u (D.pos y) ∧
      squareCycles_aux_piece C u (D.pos w) ∧ A ⊆ D.image (M.Y q) ∧ B ⊆ D.image (M.Y q) ∧
      C ⊆ D.image (M.Y q) ∧ A ∩ B ⊆ {u} ∧ C ∩ A ⊆ {u} ∧ C ∩ B ⊆ {u} ∧
      A ∪ B ⊆ D.image (M.Q S) ∧
      ∀ Z, A ⊆ Z → B ⊆ Z → D.edge (M.f l) ⊆ Z → D.edge (M.f k) ⊆ Z →
        squareCycles_aux_patch D M S Z q := by
  obtain ⟨P,z,A,B,C,f,g,la,lb,lc,un,sc,ab,ac⟩ :=
    squareCycles_aux_tripod hD (M.nodeSubgraph q) (M.trees q) a.2.2.2.1 b.2.2.2.1 c
  have sub : A ∪ B ⊆ D.image (M.Y q) := by
    rw [un]
    exact squareCycles_aux_in D P _ _ (fun i _ ↦ P.mem _) (fun i _ _ ↦ (P.follows i).edge_mem)
  refine ⟨z,A,B,C,la,lb,lc,Set.subset_union_left.trans sub,Set.subset_union_right.trans sub,
    sc,ab,fun _ h ↦ ac ⟨Or.inl h.2,h.1⟩,fun _ h ↦ ac ⟨Or.inr h.2,h.1⟩,
    un.subset.trans (squareCycles_aux_rimPath D P ne (f.symm ▸ a) (g.symm ▸ b)),?_⟩
  intro Z i j l k
  exact squareCycles_aux_patchAt hs P ne (f.symm ▸ a) (g.symm ▸ b) l k
    (un.symm.subset.trans (Set.union_subset i j))

private lemma squareCycles_aux_portContact (hD : D.Polygonal) {S} {L K J : Strip}
    {q r u v A B C E F H} (p : squareCycles_aux_port S L)
    (h : squareCycles_aux_leg D L q r u v A B)
    (k : squareCycles_aux_leg D K q r u v C E)
    (j : squareCycles_aux_leg D J q r u v F H)
    (s : squareCycles_aux_sep K L) (s' : squareCycles_aux_sep J L)
    (a : ∀ i ∈ Set.Icc 0 K.n, (K.q i).val ∈ S.points)
    (b : ∀ i ∈ Set.Icc 0 J.n, (J.q i).val ∈ S.points) :
    squareCycles_aux_contact (M.region D S.pointsᶜ) (squareCycles_aux_band D K C E)
      (squareCycles_aux_band D J F H) (squareCycles_aux_band D L A B) := by
  obtain ⟨i,lo,hi,o,mem,step⟩ := p
  have skip (X : Strip) (sep : squareCycles_aux_sep X L)
      (f : ∀ j ∈ Set.Icc 0 X.n, (X.q j).val ∈ S.points) (j) (hj : j ∈ Set.Icc 0 X.n) :
      X.q j ≠ L.q i ∧ X.q j ≠ o :=
    ⟨fun e ↦ (sep j hj i ⟨lo.le,hi.le⟩ e).elim (fun l ↦ lo.ne' l.2) (fun l ↦ hi.ne l.2),
      fun e ↦ mem (e ▸ f j hj)⟩
  exact squareCycles_aux_contactAt hD h k j i lo.le hi o mem step (skip K s a) (skip J s' b)

private lemma squareCycles_aux_allInside {S} (T : squareCycles_aux_lanes M S) :
    ∀ i ∈ Set.Icc 0 T.J.n, (T.J.q i).val ∈ S.points := by
  intro i hi
  have n := T.L.pos
  rcases hi.1.eq_or_lt with e | a
  · rw [← e,T.c]
    exact (T.left _ ⟨le_rfl,by omega⟩).1
  rcases hi.2.eq_or_lt with e | b
  · rw [e,T.d]
    exact (T.left _ ⟨by omega,le_rfl⟩).1
  have := T.mid _ a b
  simp only [Square.expand,Square.points,Set.mem_Icc,Prod.le_def] at this ⊢
  omega

private lemma squareCycles_aux_symmetric {L K : Strip} (s : squareCycles_aux_sep L K) :
    squareCycles_aux_sep K L := by
  intro i hi j hj e
  exact (s j hj i hi e.symm).imp And.symm And.symm

private lemma squareCycles_aux_arcOpen {x y A} (a : squareCycles_aux_arc A x y) :
    IsPreconnected (A \ {x,y}) := by
  obtain ⟨p,inj,rfl⟩ := a
  have eq : Set.range p \ {x,y} = p '' Set.Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨t,rfl⟩,h⟩
      exact ⟨t,⟨lt_of_le_of_ne bot_le (by rintro rfl; exact h (Or.inl p.source)),
        lt_of_le_of_ne le_top (by rintro rfl; exact h (Or.inr p.target))⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨⟨_,rfl⟩,fun e ↦ e.elim (fun e ↦ ht.1.ne' (inj (e.trans p.source.symm)))
      (fun e ↦ ht.2.ne (inj ((Set.mem_singleton_iff.mp e).trans p.target.symm)))⟩
  rw [eq]
  exact isPreconnected_Ioo.image _ p.continuous.continuousOn

private lemma squareCycles_aux_sides {S} (hD : D.Polygonal) (hs : S.Valid t)
    (T : squareCycles_aux_lanes M S)
    {u v A B C E F H}
    (l : squareCycles_aux_leg D T.L (T.L.q 0) (T.L.q T.L.n) u v A B)
    (k : squareCycles_aux_leg D T.K (T.L.q 0) (T.L.q T.L.n) u v C E)
    (j : squareCycles_aux_leg D T.J (T.L.q 0) (T.L.q T.L.n) u v F H)
    (ac : A ∩ C ⊆ {u}) (be : B ∩ E ⊆ {v})
    (fa : F ∩ A ⊆ {u}) (hb : H ∩ B ⊆ {v})
    (fc : F ∩ C ⊆ {u}) (he : H ∩ E ⊆ {v})
    (cover : squareCycles_aux_band D T.L A B ∪ squareCycles_aux_band D T.K C E =
      D.image (M.Q S)) : squareCycles_aux_good M D S := by
  let Q := D.image (M.Q S)
  let X := squareCycles_aux_band D T.L A B
  let Y := squareCycles_aux_band D T.K C E
  let Z := squareCycles_aux_band D T.J F H
  let I := M.region D (S.expand (-1)).points
  let O := M.region D S.pointsᶜ
  obtain ⟨px,ax⟩ := squareCycles_aux_bandArc hD l
  obtain ⟨py,ay⟩ := squareCycles_aux_bandArc hD k
  obtain ⟨pz,az⟩ := squareCycles_aux_bandArc hD j
  have inter : X ∩ Y = {u,v} := by
    refine Set.Subset.antisymm (squareCycles_aux_bandMeet l k T.lk ac be) ?_
    have ex := squareCycles_aux_ends ⟨px,Or.inl ax⟩
    have ey := squareCycles_aux_ends ⟨py,Or.inl ay⟩
    exact Set.insert_subset ⟨ex.1,ey.1⟩ (Set.singleton_subset_iff.mpr ⟨ex.2,ey.2⟩)
  have curve : Disk.Curve Q := by
    unfold Q
    rw [← cover]
    exact squareCycles_aux_curve ax ay inter.subset
  have poly : Disk.Polygonal Q := by
    unfold Q
    rw [← cover]
    exact squareCycles_aux_union px py
  obtain ⟨⟨⟨x,hx⟩,ci⟩,⟨⟨y,hy⟩,co⟩⟩ := squareCycles_aux_regions hD M S hs
  have inoff : I ⊆ Qᶜ := by
    have d₁ := squareCycles_aux_misses (U := (S.expand (-1)).points) l (fun i hi ↦ (T.left i hi).2)
    have d₂ := squareCycles_aux_misses (U := (S.expand (-1)).points) k (fun i hi ↦ (T.right i hi).2)
    exact Set.disjoint_left.mp (show Disjoint I Q by
      unfold Q; rw [← cover]; exact Set.disjoint_union_right.mpr ⟨d₁,d₂⟩)
  have outoff : O ⊆ Qᶜ := by
    unfold Q
    rw [← cover]
    apply Set.disjoint_left.mp
    exact Set.disjoint_union_right.mpr
      ⟨squareCycles_aux_misses l (fun i hi f ↦ f (T.left i hi).1),
       squareCycles_aux_misses k (fun i hi f ↦ f (T.right i hi).1)⟩
  let U := connectedComponentIn Qᶜ x
  let W := connectedComponentIn Qᶜ y
  have hu : Side Q U := ⟨x,inoff hx,rfl⟩
  have hw : Side Q W := ⟨y,outoff hy,rfl⟩
  have inside : I ⊆ U := ci.subset_connectedComponentIn hx inoff
  have outside : O ⊆ W := co.subset_connectedComponentIn hy outoff
  obtain ⟨reg,disk⟩ := squareCycles_aux_regular hu curve
  have eq : M.disk D S = closure U := by
    unfold GridModel.disk
    congr 1
    exact Set.Subset.antisymm (Set.iUnion₂_subset fun z hz ↦
      (connectedComponentIn_eq (inside hz)).symm.subset)
      (Set.subset_iUnion₂_of_subset x hx Set.Subset.rfl)
  suffices ne : U ≠ W by
    exact ⟨⟨U,W,hu,hw,ne,inside,outside,eq,by rw [eq,reg]⟩,by rw [eq]; exact disk⟩
  intro same
  have sub : Z \ {u,v} ⊆ Qᶜ := by
    rintro z ⟨a,b⟩ m
    rcases cover.symm.subset m with m | m
    · exact b (squareCycles_aux_bandMeet j l T.jl fa hb ⟨a,m⟩)
    exact b (squareCycles_aux_bandMeet j k T.jk fc he ⟨a,m⟩)
  have n := T.J.pos
  have hit := T.J.follow 0 le_rfl (by omega)
  have zI : D.pos (T.J.y 0) ∈ I := squareCycles_aux_treePoint D M
    (T.mid (0+1) (by omega) (by omega)) (T.J.toY _ le_rfl (by omega))
  have zZ : D.pos (T.J.y 0) ∈ Z \ {u,v} := by
    refine ⟨Or.inl (Or.inr (Or.inl ⟨0,le_rfl,by omega,squareCycles_aux_endMem D hit.inc_right⟩)),?_⟩
    intro e
    exact inoff zI (cover.subset (Or.inl (inter.symm.subset e).1))
  have zU : Z \ {u,v} ⊆ U := by
    unfold U
    rw [connectedComponentIn_eq (inside zI)]
    exact (squareCycles_aux_arcOpen az).subset_connectedComponentIn zZ sub
  have miss : Disjoint O Z :=
    squareCycles_aux_misses j (fun i hi f ↦ f (squareCycles_aux_allInside T i hi))
  exact squareCycles_aux_cross hu curve poly reg disk.1 az pz ax ay cover inter zU co
    (same.symm ▸ outside) miss
    (squareCycles_aux_portContact hD T.portK k j l T.jk T.lk
      (squareCycles_aux_allInside T) (fun i hi ↦ (T.left i hi).1))
    (squareCycles_aux_portContact hD T.portL l j k T.jl (squareCycles_aux_symmetric T.lk)
      (squareCycles_aux_allInside T) (fun i hi ↦ (T.right i hi).1))

private lemma squareCycles_aux_goodAt (hD : D.Polygonal) (M : GridModel R t)
    (S : Square) (hs : S.Valid t) : squareCycles_aux_good M D S := by
  obtain ⟨T⟩ := squareCycles_aux_lanesExist M S hs
  have ln := T.L.pos
  have kn := T.K.pos
  have jn := T.J.pos
  have l₀ := (squareCycles_aux_at T.left 0 le_rfl (by omega)).1
  have k₀ := (squareCycles_aux_at T.right 0 le_rfl (by omega)).1
  have j₀ := T.J.fromX 0 le_rfl (by omega)
  rw [T.a] at k₀
  rw [T.c] at j₀
  obtain ⟨u,A,C,F,ha,hc,hf,sa,sc,sf,ac,fa,fc,sub₀,patch₀⟩ :=
    squareCycles_aux_root hD hs (squareCycles_aux_dist _ _ T.lk le_rfl (by omega) le_rfl (by omega))
      l₀ k₀ j₀
  have l₁ := (squareCycles_aux_at T.left (T.L.n-1) (by omega) (by omega)).2
  have k₁ := (squareCycles_aux_at T.right (T.K.n-1) (by omega) (by omega)).2
  have j₁ := squareCycles_aux_right T.J
  rw [sub_add_cancel] at l₁
  rw [sub_add_cancel,T.b] at k₁
  rw [T.d] at j₁
  obtain ⟨v,B,E,H,hb,he,hh,sb,se,sh,be,db,de,sub₁,patch₁⟩ :=
    squareCycles_aux_root hD hs (squareCycles_aux_dist _ _ T.lk
      (show 0 ≤ T.L.n-1 by omega) (by omega) (show 0 ≤ T.K.n-1 by omega) (by omega))
      l₁ k₁ j₁
  have l : squareCycles_aux_leg D T.L (T.L.q 0) (T.L.q T.L.n) u v A B :=
    ⟨rfl,rfl,ha,hb,sa,sb⟩
  have k : squareCycles_aux_leg D T.K (T.L.q 0) (T.L.q T.L.n) u v C E :=
    ⟨T.a,T.b,hc,he,sc,se⟩
  have j : squareCycles_aux_leg D T.J (T.L.q 0) (T.L.q T.L.n) u v F H :=
    ⟨T.c,T.d,hf,hh,sf,sh⟩
  apply squareCycles_aux_sides hD hs T l k j ac be fa db fc de
  let Z := squareCycles_aux_band D T.L A B ∪ squareCycles_aux_band D T.K C E
  change Z = _
  refine Set.Subset.antisymm (Set.union_subset
    (Set.union_subset (Set.union_subset (Set.subset_union_left.trans sub₀)
      (squareCycles_aux_lineSub D T.left)) (Set.subset_union_left.trans sub₁))
    (Set.union_subset (Set.union_subset (Set.subset_union_right.trans sub₀)
      (squareCycles_aux_lineSub D T.right)) (Set.subset_union_right.trans sub₁)))
    (squareCycles_aux_cover ?_)
  have lz : squareCycles_aux_line D T.L T.L.n ⊆ Z := fun _ x ↦ Or.inl (Or.inl (Or.inr x))
  have kz : squareCycles_aux_line D T.K T.K.n ⊆ Z := fun _ x ↦ Or.inr (Or.inl (Or.inr x))
  have at₀ := patch₀ Z (fun _ h ↦ Or.inl (Or.inl (Or.inl h))) (fun _ h ↦ Or.inr (Or.inl (Or.inl h)))
    (fun _ h ↦ lz (Or.inl ⟨0,le_rfl,by omega,h⟩)) (fun _ h ↦ kz (Or.inl ⟨0,le_rfl,by omega,h⟩))
  have at₁ := patch₁ Z (fun _ h ↦ Or.inl (Or.inr h)) (fun _ h ↦ Or.inr (Or.inr h))
    (fun _ h ↦ lz (Or.inl ⟨T.L.n-1,by omega,by omega,h⟩))
    (fun _ h ↦ kz (Or.inl ⟨T.K.n-1,by omega,by omega,h⟩))
  intro q hq
  rcases T.cover q hq with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rcases hi.1.eq_or_lt with e | a
    · rwa [← e]
    rcases hi.2.eq_or_lt with e | b
    · rwa [e]
    exact squareCycles_aux_midPatch hs T.left lz i a b
  rcases hi.1.eq_or_lt with e | a
  · rwa [← e,T.a]
  rcases hi.2.eq_or_lt with e | b
  · rwa [e,T.b]
  exact squareCycles_aux_midPatch hs T.right kz i a b

end

/-- Lemma D.23 (Square cycles). Fix the polygonal drawing and the model of Lemma D.22.
In(S) and Out(S) lie on opposite sides of Q(S). The resulting disks nest strictly
or are disjoint for the indicated squares. A flap cannot straddle the boundary and
each node in the disk can reach it inside the disk. Expanding by two forces distance
at least three and disjoint hulls, including the three specified families of nodes. -/
theorem squareCycles (R : RuralCompass α β ι) (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (t : ℤ) (ht : t = ((R.H.h : ℤ) - 20) / 40) (M : GridModel R t) (S : Square) (hS : S.Valid t) :
    let B := M.disk D S
    let Q := M.Q S
    (∃ U W, Side (D.image Q) U ∧ Side (D.image Q) W ∧ U ≠ W ∧
      M.region D (S.expand (-1)).points ⊆ U ∧ M.region D S.pointsᶜ ⊆ W ∧ B = closure U) ∧
    ClosedDisk B (D.image Q) ∧
    (∀ S' : Square, S'.Valid t →
      (S'.points ⊆ (S.expand (-1)).points → M.disk D S' ⊆ interior B) ∧
      (Disjoint S'.points S.points → Disjoint (M.disk D S') B)) ∧
    (∀ A, R.nd A ⊆ nodesIn D B ∨ Disjoint (R.nd A) (nodesIn D (interior B))) ∧
    (∀ x ∈ nodesIn D B, ∃ P : GraphPath R.nodeGraph,
      P.first = x ∧ P.last ∈ Q.vertexSet ∧ D.path P ⊆ B) ∧
    ((S.expand 2).Valid t →
      let outside := nodesIn D (M.disk D (S.expand 2))ᶜ
      (∀ P : GraphPath R.nodeGraph, P.first ∈ nodesIn D B → P.last ∈ outside → 3 ≤ P.length) ∧
      (∀ N ⊆ nodesIn D B, ∀ N' ⊆ outside, Disjoint (R.hull N) (R.hull N')) ∧
      (∀ q : Index t, q.val ∉ (S.expand 2).points → (M.Y q).vertexSet ⊆ outside) ∧
      (∀ S' : Square, S'.Valid t →
        (Disjoint S'.points (S.expand 2).points → nodesIn D (M.disk D S') ⊆ outside) ∧
        ((S.expand 3).points ⊆ S'.points → (M.Q S').vertexSet ⊆ outside))) := by
  exact squareCycles_aux_complete (squareCycles_aux_goodAt hD M) S hS

end GroupOptimization.DeltaModularIP
end

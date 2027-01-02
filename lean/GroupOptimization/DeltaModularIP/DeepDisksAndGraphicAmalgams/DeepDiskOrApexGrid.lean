import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.CaseBFenceDisjointness
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.CaseBFencePositions
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.EdgeInOneSide
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.DeepDiskOrApexGrid.Number
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.DeepDiskOrApexGridHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set

variable {R : Deep.RuralCompass U E I} (W : Deep.WorkingSquares R)

private theorem deepDiskOrApexGrid_aux_walk (B : Set Sphere) (P : Deep.GraphPath R.nodeGraph)
    (sub : W.D.path P ⊆ B) (x y : ↥(deepDiskOrApexGrid_aux_nodes W.D B))
    (a : P.first = x.val) (b : P.last = y.val) :
    (deepDiskOrApexGrid_aux_graph W.D B).reaches univ univ x y := by
  let v (i) : deepDiskOrApexGrid_aux_nodes W.D B := ⟨P.vertex i,P.mem i,sub (.inl ⟨_,mem_range_self i,rfl⟩)⟩
  have w (i) : (deepDiskOrApexGrid_aux_graph W.D B).reaches univ univ (v 0) (v i) := by
    induction i using Fin.induction with
    | zero => exact ⟨trivial,trivial,.refl⟩
    | succ i ih =>
      let e : deepDiskOrApexGrid_aux_drawn W.D B := ⟨P.edge i,(P.follows i).edge_mem,
        fun _ h ↦ sub (.inr (mem_iUnion.mpr ⟨i,h⟩))⟩
      exact ⟨trivial,trivial,ih.2.2.tail
        ⟨trivial,trivial,e,trivial,deepDiskOrApexGrid_aux_adj W.D B e _ _ (P.follows i)⟩⟩
  rw [← show v 0 = x from Subtype.ext a,← show v (Fin.last _) = y from Subtype.ext b]
  exact w _

private theorem deepDiskOrApexGrid_aux_around (A : Cycle G) (i) :
    G.reaches univ univ (A.v 0) (A.v i) := by
  induction i using Fin.induction with
  | zero => exact ⟨trivial,trivial,.refl⟩
  | succ j ih =>
    exact ⟨trivial,trivial,ih.2.2.tail
      ⟨trivial,trivial,A.e j.castSucc,trivial,by simpa [next] using A.joins j.castSucc⟩⟩

private theorem deepDiskOrApexGrid_aux_patchConn (S : Deep.Square) (valid : S.Valid W.t)
    (A : Cycle (deepDiskOrApexGrid_aux_graph W.D (W.M.disk W.D S)))
    (trace : A.trace (deepDiskOrApexGrid_aux_drawing W.D (W.M.disk W.D S)) = W.D.image (W.M.Q S)) :
    (deepDiskOrApexGrid_aux_graph W.D (W.M.disk W.D S)).connected univ univ := by
  let B := W.M.disk W.D S
  let L := deepDiskOrApexGrid_aux_drawing W.D B
  have all (x : deepDiskOrApexGrid_aux_nodes W.D B) : (deepDiskOrApexGrid_aux_graph W.D B).reaches univ univ (A.v 0) x := by
    obtain ⟨P,a,b,h⟩ := (squareCycles R W.D W.polygonal W.t W.height W.M S valid).2.2.2.2.1
      x.val x.property
    let y : deepDiskOrApexGrid_aux_nodes W.D B := ⟨P.last,(GridPathFacts.sub _ _).1 b,
      h (.inl ⟨_,mem_range_self (Fin.last _),rfl⟩)⟩
    have m : L.atV y ∈ A.trace L := trace.symm.subset (.inl ⟨_,b,rfl⟩)
    obtain ⟨i,eq⟩ := (DrawingFacts.ring_trace L A y).mp m
    have w := deepDiskOrApexGrid_aux_around A i
    rw [eq] at w
    exact deepDiskOrApexGrid_aux_then w (deepDiskOrApexGrid_aux_rev (deepDiskOrApexGrid_aux_walk W B P h x y a rfl))
  exact ⟨⟨A.v 0,trivial⟩,fun x _ y _ ↦ deepDiskOrApexGrid_aux_then (deepDiskOrApexGrid_aux_rev (all x)) (all y)⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I} (W : Deep.WorkingSquares R)

private def deepDiskOrApexGrid_aux_ring (S : Deep.Square) (n : ℕ) (i : Fin (n+1)) :=
  S.expand ((i.val : ℤ) - (3 + 2*n))

private theorem deepDiskOrApexGrid_aux_shrink {t : ℤ} {S : Deep.Square} (valid : S.Valid t)
    {i : ℤ} (neg : i ≤ 0) (large : 2 ≤ S.s + 2*i) : (S.expand i).Valid t := by
  refine ⟨large,Subset.trans ?_ valid.2⟩
  simp only [Deep.Square.points,Deep.Square.expand,subset_def,mem_Icc,Prod.le_def]
  exact fun _ _ ↦ by omega

private theorem deepDiskOrApexGrid_aux_nesting {S : Deep.Square} {a b : ℤ} (lt : a < b)
    (a' : (S.expand a).Valid W.t) (b' : (S.expand b).Valid W.t) :
    W.M.disk W.D (S.expand a) ⊆ interior (W.M.disk W.D (S.expand b)) := by
  apply ((squareCycles R W.D W.polygonal W.t W.height W.M _ b').2.2.1 _ a').1
  simp only [Deep.Square.points,Deep.Square.expand,subset_def,mem_Icc,Prod.le_def]
  exact fun _ _ ↦ by omega

private theorem deepDiskOrApexGrid_aux_avoidFrontier {A B : Set Sphere} (closed : IsClosed A)
    (nest : A ⊆ interior B) : Disjoint (frontier A) (frontier B) :=
  disjoint_left.mpr (fun _ a b ↦ b.2 (nest (closed.frontier_subset a)))

private theorem deepDiskOrApexGrid_aux_cycles [Fintype U] [Fintype I] {S : Deep.Square} (valid : S.Valid W.t)
    {n : ℕ} (large : 5*(n : ℤ)+8 ≤ S.s) :
    let B := W.M.disk W.D (S.expand (-2))
    let G := deepDiskOrApexGrid_aux_graph W.D B
    let L := deepDiskOrApexGrid_aux_drawing W.D B
    G.connected univ univ ∧ ∃ (rim : Cycle G) (C : Fin (n+1) → Cycle G),
      diskCycles L B rim C (fun j ↦ W.M.disk W.D (deepDiskOrApexGrid_aux_ring S n j)) := by
  intro B G L
  let T := deepDiskOrApexGrid_aux_ring S n
  let A (i) := W.M.disk W.D (T i)
  have vr : (S.expand (-2)).Valid W.t := deepDiskOrApexGrid_aux_shrink valid (by norm_num) (by omega)
  have vi (i) : (T i).Valid W.t := deepDiskOrApexGrid_aux_shrink valid (by omega) (by omega)
  have nest (i j) (lt : i < j) : A i ⊆ interior (A j) :=
    deepDiskOrApexGrid_aux_nesting W (by omega) (vi i) (vi j)
  have inner (i) : A i ⊆ interior B := deepDiskOrApexGrid_aux_nesting W (by omega) (vi i) vr
  obtain ⟨rim,_,trace⟩ := deepDiskOrApexGrid_aux_boundaryTrace W B _ vr Subset.rfl
  have fr : rim.trace L = frontier B :=
    trace.trans (squareCycles R W.D W.polygonal W.t W.height W.M _ vr).2.1.1.symm
  have rimDisk : ClosedDisk B := by
    obtain ⟨s,_,mem,_,_,_,_,eq⟩ := (squareCycles R W.D W.polygonal W.t W.height W.M _ vr).1
    exact ⟨_,s,DrawingFacts.ring_curve L rim,graphicAmalgamAtDeepDiskOrApexGrid_aux_polygonalCycle L (deepDiskOrApexGrid_aux_poly W.D B W.polygonal) rim,
      trace.symm ▸ mem,eq⟩
  choose C count tr using fun i ↦ deepDiskOrApexGrid_aux_boundaryTrace W B (T i) (vi i)
    ((inner i).trans interior_subset)
  have front (i) : (C i).trace L = frontier (A i) :=
    (tr i).trans (squareCycles R W.D W.polygonal W.t W.height W.M _ (vi i)).2.1.1.symm
  have apart (i j) (lt : i < j) : Disjoint (range (C i).v) (range (C j).v) := by
    refine disjoint_left.mpr fun x hx hy ↦ disjoint_left.mp
      (deepDiskOrApexGrid_aux_avoidFrontier isClosed_closure (nest i j lt))
      ((front i).subset ((DrawingFacts.ring_trace L _ _).mpr hx))
      ((front j).subset ((DrawingFacts.ring_trace L _ _).mpr hy))
  refine ⟨deepDiskOrApexGrid_aux_patchConn W _ vr rim trace,rim,C,rimDisk,deepDiskOrApexGrid_aux_poly W.D B W.polygonal,
    deepDiskOrApexGrid_aux_image W.D B,fr,?_,?_,fun i ↦ nest i.castSucc i.succ i.castSucc_lt_succ⟩
  · intro i j ne
    exact (lt_or_gt_of_ne ne).elim (apart i j) (fun h ↦ (apart j i h).symm)
  intro i
  obtain ⟨s,_,mem,_,_,_,_,eq⟩ := (squareCycles R W.D W.polygonal W.t W.height W.M _ (vi i)).1
  have sub : s ⊆ interior B := subset_closure.trans (eq.symm.subset.trans (inner i))
  refine ⟨count i,?_,s,?_,disjoint_left.mpr (fun _ h m ↦ m.2 (sub h)),eq⟩
  · exact disjoint_left.mpr fun _ x y ↦ disjoint_left.mp
      (deepDiskOrApexGrid_aux_avoidFrontier isClosed_closure (inner i))
      ((front i).subset ((DrawingFacts.ring_trace L _ _).mpr x))
      (fr.subset ((DrawingFacts.ring_trace L _ _).mpr y))
  rw [tr i]
  exact mem

end

section

open scoped Sym2
open Set

variable {X : Type} [Fintype U] {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}
  (P : deepDiskOrApexGrid_aux_plan R q)

private abbrev deepDiskOrApexGrid_aux_sig := Σ j : Fin P.n, ↥(deepDiskOrApexGrid_aux_block P j).marks

omit [Fintype U] in
private theorem deepDiskOrApexGrid_aux_endsAt {e x y} (h : R.nodeGraph.IsLink e x y) :
    x ∈ R.nd e.1 ∧ y ∈ R.nd e.1 ∧ x ≠ y := by
  have p : e.2 = s(x,y) := h.2.2.2
  exact ⟨h.2.2.1.2 _ (by rw [p]; simp),h.2.2.1.2 _ (by rw [p]; simp),
    fun eq ↦ h.2.2.1.1 (p.symm ▸ Sym2.mk_isDiag_iff.mpr eq)⟩

private theorem deepDiskOrApexGrid_aux_name (m : deepDiskOrApexGrid_aux_sig P) :
    ∃ e : Deep.NodeEdge U I, e.1 = P.cell m.1 ∧ e ∈ R.nodeGraph.edgeSet ∧
      ∀ u v, R.nodeGraph.IsLink e u v →
        m.2.val = (deepDiskOrApexGrid_aux_number R (P.cell m.1)).row u - (deepDiskOrApexGrid_aux_number R (P.cell m.1)).row v := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := deepDiskOrApexGrid_aux_marks _ _ _ m.2.property
  have link : R.nodeGraph.IsLink (P.cell m.1,s(x,y)) x y := by
    refine ⟨mem_iUnion.mpr ⟨_,hx⟩,mem_iUnion.mpr ⟨_,hy⟩,
      ⟨fun h ↦ ne (Sym2.mk_isDiag_iff.mp h),?_⟩,rfl⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl <;> assumption
  refine ⟨_,rfl,link.edge_mem,?_⟩
  intro u v h
  rcases h.eq_and_eq_or_eq_and_eq link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  rw [eq]
  apply LinearMap.ext
  intro z
  rw [LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_add_neg,sub_eq_add_neg,
    CharTwo.neg_eq,CharTwo.neg_eq,add_comm]

private def deepDiskOrApexGrid_aux_pair (m : deepDiskOrApexGrid_aux_sig P) := (deepDiskOrApexGrid_aux_name P m).choose

private theorem deepDiskOrApexGrid_aux_pairSpec (m : deepDiskOrApexGrid_aux_sig P) :
    (deepDiskOrApexGrid_aux_pair P m).1 = P.cell m.1 ∧ deepDiskOrApexGrid_aux_pair P m ∈ R.nodeGraph.edgeSet ∧
      ∀ u v, R.nodeGraph.IsLink (deepDiskOrApexGrid_aux_pair P m) u v →
        m.2.val = (deepDiskOrApexGrid_aux_number R (P.cell m.1)).row u - (deepDiskOrApexGrid_aux_number R (P.cell m.1)).row v :=
  (deepDiskOrApexGrid_aux_name P m).choose_spec

private theorem deepDiskOrApexGrid_aux_pairInj : Injective (deepDiskOrApexGrid_aux_pair P) := by
  rintro ⟨i,m⟩ ⟨j,n⟩ h
  obtain ⟨a,b,c⟩ := deepDiskOrApexGrid_aux_pairSpec P ⟨i,m⟩
  obtain ⟨d,_,f⟩ := deepDiskOrApexGrid_aux_pairSpec P ⟨j,n⟩
  obtain rfl : i = j := P.cell.injective (a.symm.trans ((congrArg Prod.fst h).trans d))
  obtain ⟨x,y,link⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet b
  rw [h] at c link
  exact congrArg (Sigma.mk i) (Subtype.ext ((c x y link).trans (f x y link).symm))

private theorem deepDiskOrApexGrid_aux_value {y a z} (fit : deepDiskOrApexGrid_aux_fit P y a z) (m : deepDiskOrApexGrid_aux_sig P)
    {x v} (link : R.nodeGraph.IsLink (deepDiskOrApexGrid_aux_pair P m) x v) :
    y (.inr m) = a (some x) - a (some v) := by
  obtain ⟨e,_,h⟩ := deepDiskOrApexGrid_aux_pairSpec P m
  obtain ⟨hx,hv,_⟩ := deepDiskOrApexGrid_aux_endsAt link
  rw [e] at hx hv
  exact fit.2 _ _ _ hx hv m.2 (h x v link)

private theorem deepDiskOrApexGrid_aux_pairOnto {e} (he : e ∈ R.nodeGraph.edgeSet)
    (cell : e.1 ∈ range P.cell) : e ∈ range (deepDiskOrApexGrid_aux_pair P) := by
  obtain ⟨j,hj⟩ := cell
  obtain ⟨x,y,h⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet he
  obtain ⟨hx,hy,ne⟩ := deepDiskOrApexGrid_aux_endsAt h
  rw [← hj] at hx hy
  let d := deepDiskOrApexGrid_aux_number R (P.cell j)
  let m : deepDiskOrApexGrid_aux_sig P :=
    ⟨j,⟨d.row x - d.row y,deepDiskOrApexGrid_aux_pin d (deepDiskOrApexGrid_aux_onto P j) hx hy ne⟩⟩
  obtain ⟨a,b,_⟩ := deepDiskOrApexGrid_aux_pairSpec P m
  obtain ⟨s,t,k⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet b
  have same (p : Bits (Option U)) : p (some s) - p (some t) = p (some x) - p (some y) := by
    obtain ⟨w,fit⟩ := deepDiskOrApexGrid_aux_exists P p 0
    exact (deepDiskOrApexGrid_aux_value P fit m k).symm.trans (fit.2 _ _ _ hx hy m.2 rfl)
  have hx' : x = s ∨ x = t := by
    by_contra! hs
    simpa [hs.1,hs.2,ne] using same (fun u ↦ if some x = u then 1 else 0)
  have hy' : y = s ∨ y = t := by
    by_contra! hs
    simpa [hs.1,hs.2,ne.symm] using same (fun u ↦ if some y = u then 1 else 0)
  refine ⟨m,Prod.ext (a.trans hj) ?_⟩
  have u : (deepDiskOrApexGrid_aux_pair P m).2 = s(s,t) := k.2.2.2
  have v : e.2 = s(x,y) := h.2.2.2
  rw [u,v,Sym2.eq_iff]
  grind

end

section

open Set

variable {R : Deep.RuralCompass U E I} (D : Deep.Drawing R.nodeGraph) {B : Set Sphere}

private theorem deepDiskOrApexGrid_aux_rimGraph (A : Cycle (deepDiskOrApexGrid_aux_graph D B)) :
    ∃ Y ≤ R.nodeGraph, Deep.IsCycle Y ∧ D.image Y = A.trace (deepDiskOrApexGrid_aux_drawing D B) := by
  let v := A.v.trans (⟨Subtype.val,Subtype.val_injective⟩ : ↥(deepDiskOrApexGrid_aux_nodes D B) ↪ U)
  let f := A.e.trans (⟨Subtype.val,Subtype.val_injective⟩ : ↥(deepDiskOrApexGrid_aux_drawn D B) ↪ Deep.NodeEdge U I)
  let Y := (R.nodeGraph.restrict (range f)).induce (range v)
  have link (i) : R.nodeGraph.IsLink (f i) (v i) (v (next A.last i)) := by
    change R.nodeGraph.IsLink (A.e i).val (A.v i).val (A.v (next _ i)).val
    rcases A.joins i with ⟨h,k⟩|⟨h,k⟩
    · rw [← h,← k]
      exact deepDiskOrApexGrid_aux_ends _ _ _
    rw [← h,← k]
    exact (deepDiskOrApexGrid_aux_ends _ _ _).symm
  have step (i) : Y.IsLink (f i) (v i) (v (next A.last i)) :=
    ⟨⟨mem_range_self i,link i⟩,mem_range_self _,mem_range_self _⟩
  have edges : Y.edgeSet = range f := by
    ext e
    constructor
    · rintro ⟨x,y,h⟩
      exact h.1.1
    rintro ⟨i,rfl⟩
    exact (step i).edge_mem
  refine ⟨Y,le_trans (_root_.Graph.induce_le ?_) _root_.Graph.restrict_le,
    ⟨_,v,f,Nat.succ_pos _,rfl,edges,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (link i).left_mem
  · intro i
    have eq : finRotate (A.last+1) i = next A.last i := by
      cases i using Fin.lastCases with
      | last => simp [next]
      | cast j =>
        rw [show next _ j.castSucc = j.succ by simp [next]]
        exact finRotate_of_lt j.isLt
    rw [eq]
    exact step _
  apply Subset.antisymm
  · rintro z (⟨x,⟨j,rfl⟩,rfl⟩|h)
    · exact (DrawingFacts.ring_trace (deepDiskOrApexGrid_aux_drawing D B) A _).mpr (mem_range_self j)
    obtain ⟨e,he,hz⟩ := mem_iUnion₂.mp h
    obtain ⟨i,rfl⟩ := edges.subset he
    exact mem_iUnion.mpr ⟨i,hz⟩
  intro z hz
  obtain ⟨i,h⟩ := mem_iUnion.mp hz
  exact .inr (mem_iUnion₂.mpr ⟨_,(step i).edge_mem,h⟩)

private theorem deepDiskOrApexGrid_aux_out (A : Cycle (deepDiskOrApexGrid_aux_graph D B)) (poly : D.Polygonal)
    (fr : A.trace (deepDiskOrApexGrid_aux_drawing D B) = frontier B) (disk : ClosedDisk B)
    {e x y} (link : R.nodeGraph.IsLink e x y)
    (inside : D.pos x ∈ interior B) : D.edge e ⊆ B := by
  obtain ⟨Y,sub,cycle,eq⟩ := deepDiskOrApexGrid_aux_rimGraph D A
  have boundary := eq.trans fr
  have closed := (DrawingFacts.cap disk).1
  have off : e ∉ Y.edgeSet := fun h ↦
    (boundary.subset (.inl ⟨x,((_root_.Graph.IsSubgraph.isLink_iff sub h).mpr link).left_mem,rfl⟩)).2
      inside
  obtain ⟨S,hS,side,hx,hy⟩ := edgeInOneSide R D poly Y sub cycle _ _ _ link off
  rw [boundary] at hS
  obtain ⟨_,curve,_,hs⟩ := DrawingFacts.cap disk
  have hit : D.pos x ∈ S := by
    rw [DrawingFacts.componentClosure curve hS] at hx
    exact hx.resolve_right (fun b ↦ b.2 inside)
  have same := DrawingFacts.ring_same hS hs hit inside
  have cover : closure S ⊆ B := same.symm ▸ closure_minimal interior_subset closed
  intro z hz
  by_cases endpt : z ∈ ({D.pos x,D.pos y} : Set Sphere)
  · rcases endpt with rfl|h
    · exact interior_subset inside
    exact (mem_singleton_iff.mp h).symm ▸ cover hy
  exact cover (subset_closure (side ⟨hz,endpt⟩))

end

section

open Set

variable {X : Type} [Fintype U] {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}
  (P : deepDiskOrApexGrid_aux_plan R q)

private def deepDiskOrApexGrid_aux_encode : Bits (Option U) →ₗ[ZMod 2] Bits (deepDiskOrApexGrid_aux_short P) where
  toFun p := Sum.elim (fun x ↦ deepDiskOrApexGrid_aux_letters R p 0 (q.symm x.val))
    (fun m ↦ deepDiskOrApexGrid_aux_eval R.nodeGraph (deepDiskOrApexGrid_aux_pair P m) (p ∘ some))
  map_add' := by
    intro a b
    funext e
    cases e with
    | inl x =>
      simp only [Sum.elim_inl,Pi.add_apply]
      rcases q.symm x.val with i|i|i <;> simp [deepDiskOrApexGrid_aux_letters] <;> abel
    | inr m =>
      obtain ⟨x,y,h⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (deepDiskOrApexGrid_aux_pairSpec P m).2.1
      simp only [Sum.elim_inr,Pi.add_apply,deepDiskOrApexGrid_aux_val h,comp_apply]
      abel
  map_smul' := by
    intro c a
    funext e
    cases e with
    | inl x =>
      simp only [Sum.elim_inl,Pi.smul_apply]
      rcases q.symm x.val with i|i|i <;> simp [deepDiskOrApexGrid_aux_letters,mul_sub]
    | inr m =>
      obtain ⟨x,y,h⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (deepDiskOrApexGrid_aux_pairSpec P m).2.1
      simp [deepDiskOrApexGrid_aux_val h,mul_sub]

private theorem deepDiskOrApexGrid_aux_encoded (a) : deepDiskOrApexGrid_aux_fit P (deepDiskOrApexGrid_aux_encode P a) a 0 := by
  obtain ⟨y,h⟩ := deepDiskOrApexGrid_aux_exists P a 0
  have same : deepDiskOrApexGrid_aux_encode P a = y := by
    funext e
    cases e with
    | inl x => exact (h.1 x).symm
    | inr m =>
      obtain ⟨x,v,k⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (deepDiskOrApexGrid_aux_pairSpec P m).2.1
      exact (deepDiskOrApexGrid_aux_val k (a ∘ some)).trans (deepDiskOrApexGrid_aux_value P h m k).symm
  exact same.symm ▸ h

private theorem deepDiskOrApexGrid_aux_constant (c : ZMod 2) : deepDiskOrApexGrid_aux_encode P (fun _ ↦ c) = 0 := by
  funext e
  cases e with
  | inl x =>
    change deepDiskOrApexGrid_aux_letters R (fun _ ↦ c) 0 (q.symm x.val) = 0
    rcases q.symm x.val with i|i|i <;> simp [deepDiskOrApexGrid_aux_letters,R.constants]
  | inr m =>
    obtain ⟨x,v,k⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (deepDiskOrApexGrid_aux_pairSpec P m).2.1
    exact (deepDiskOrApexGrid_aux_value P (deepDiskOrApexGrid_aux_encoded P _) m k).trans (sub_self c)

variable (D : Deep.Drawing R.nodeGraph) (B : Set Sphere)

private def deepDiskOrApexGrid_aux_selected :=
  ∀ i, (R.nd i ∩ Deep.nodesIn D B).Nonempty → i ∈ range P.cell

private theorem deepDiskOrApexGrid_aux_index (sel : deepDiskOrApexGrid_aux_selected P D B) :
    ∃ l : ↥(deepDiskOrApexGrid_aux_drawn D B) ↪ deepDiskOrApexGrid_aux_short P,
      ∀ e, ∃ m : deepDiskOrApexGrid_aux_sig P, l e = .inr m ∧ deepDiskOrApexGrid_aux_pair P m = e.val := by
  have existsM (e : ↥(deepDiskOrApexGrid_aux_drawn D B)) : ∃ m, deepDiskOrApexGrid_aux_pair P m = e.val := by
    have h := deepDiskOrApexGrid_aux_ends D B e
    exact deepDiskOrApexGrid_aux_pairOnto P e.property.1 (sel _ ⟨_,(deepDiskOrApexGrid_aux_endsAt h).1,
      ((deepDiskOrApexGrid_aux_graph D B).tail e).property⟩)
  choose f hf using existsM
  have inj : Injective f := fun e e' eq ↦
    Subtype.ext ((hf e).symm.trans ((congrArg _ eq).trans (hf e')))
  exact ⟨⟨fun e ↦ .inr (f e),Sum.inr_injective.comp inj⟩,fun e ↦ ⟨_,rfl,hf e⟩⟩

omit [Fintype U] in
private def deepDiskOrApexGrid_aux_fill (r : deepDiskOrApexGrid_aux_nodes D B) : Bits (deepDiskOrApexGrid_aux_nodes D B) →ₗ[ZMod 2] Bits (Option U) :=
  read (ZMod 2) (fun x ↦ Option.elim x r (fun v ↦ if hv : v ∈ deepDiskOrApexGrid_aux_nodes D B then ⟨v,hv⟩ else r))

omit [Fintype U] in
private theorem deepDiskOrApexGrid_aux_fillAt (r : deepDiskOrApexGrid_aux_nodes D B) (p : Bits (deepDiskOrApexGrid_aux_nodes D B)) (u : deepDiskOrApexGrid_aux_nodes D B) :
    deepDiskOrApexGrid_aux_fill D B r p (some u.val) = p u :=
  congrArg p (dite_eq_left u.property)

end

section

open Set

variable {X : Type} [Fintype U] {R : Deep.RuralCompass U E I} {q : deepDiskOrApexGrid_aux_coords R ≃ X}
  (P : deepDiskOrApexGrid_aux_plan R q) (D : Deep.Drawing R.nodeGraph) (B : Set Sphere)

private abbrev deepDiskOrApexGrid_aux_fin [Fintype X] : Fintype (deepDiskOrApexGrid_aux_short P) := by
  let _ (j : Fin P.n) : Fintype ↥(deepDiskOrApexGrid_aux_block P j).marks :=
    Fintype.ofInjective (fun z : (deepDiskOrApexGrid_aux_block P j).marks ↦
      (z.val : (Fin 2 → ZMod 2) → ZMod 2)) (DFunLike.coe_injective.comp Subtype.val_injective)
  unfold deepDiskOrApexGrid_aux_short
  infer_instance

omit [Fintype U] in
private theorem deepDiskOrApexGrid_aux_local (sel : deepDiskOrApexGrid_aux_selected P D B)
    (a b : Bits (Option U)) (base : a none = b none)
    (same : ∀ u, u ∉ Deep.nodesIn D (interior B) → a (some u) = b (some u))
    (x : {x // P.tag x = none}) :
    deepDiskOrApexGrid_aux_letters R a 0 (q.symm x.val) = deepDiskOrApexGrid_aux_letters R b 0 (q.symm x.val) := by
  have whole (i u) (hu : u ∈ (R.flap i).vertexSet) (off : i ∉ range P.cell) :
      a (some u) = b (some u) := by
    apply same
    rintro ⟨node,inB⟩
    exact off (sel _ ⟨_,(flapsAndNodes R).2.1 u node i hu,node,interior_subset inB⟩)
  have kept (u) (hu : u ∈ R.H.C) : a (some u) = b (some u) := by
    apply same
    rintro ⟨node,inB⟩
    obtain ⟨i,h⟩ := mem_iUnion.mp node
    obtain ⟨j,hj⟩ := sel i ⟨u,h,node,interior_subset inB⟩
    exact disjoint_left.mp (P.clear j) (hj.symm ▸ h.1) hu
  have tag : P.tag (q (q.symm x.val)) = none := by rw [q.apply_symm_apply]; exact x.property
  generalize q.symm x.val = e at tag ⊢
  rcases e with e|k|k
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (R.rural.edges e.property)
    have outside : i ∉ range P.cell := by
      rintro ⟨j,rfl⟩
      have h := (P.tags _ j).mpr ⟨e,rfl,hi⟩
      rw [tag] at h
      contradiction
    obtain ⟨u,v,h⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet hi
    have link := (R.rural.subgraph i).2 h
    rw [deepDiskOrApexGrid_aux_readEq _ _ _ _ _ link,deepDiskOrApexGrid_aux_readEq _ _ _ _ _ link,whole i _ h.left_mem outside,
      whole i _ h.right_mem outside]
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (R.rural.vertices (R.apexEnd k).property)
    have outside : i ∉ range P.cell := by rintro ⟨j,rfl⟩; exact P.free j k hi
    exact congrArg₂ (· - ·) base (whole _ _ hi outside)
  exact congrFun (congrArg (· + (0 : Bits (Fin R.extras))) (R.reads a b base kept)) k

private theorem deepDiskOrApexGrid_aux_extras [Fintype X] (sel : deepDiskOrApexGrid_aux_selected P D B) (poly : D.Polygonal)
    (rim : Cycle (deepDiskOrApexGrid_aux_graph D B)) (disk : ClosedDisk B)
    (fr : rim.trace (deepDiskOrApexGrid_aux_drawing D B) = frontier B) :
    ∃ (l : ↥(deepDiskOrApexGrid_aux_drawn D B) ↪ deepDiskOrApexGrid_aux_short P) (F : Type) (_ : Fintype F)
      (label : ↥(deepDiskOrApexGrid_aux_drawn D B) ⊕ F ≃ deepDiskOrApexGrid_aux_short P),
      (∀ e, ∃ m : deepDiskOrApexGrid_aux_sig P, l e = .inr m ∧ deepDiskOrApexGrid_aux_pair P m = e.val) ∧
      (∀ e, label (.inl e) = l e) ∧
      extraReadings (deepDiskOrApexGrid_aux_space P) (deepDiskOrApexGrid_aux_graph D B) (range rim.v) label := by
  obtain ⟨l,hl⟩ := deepDiskOrApexGrid_aux_index P D B sel
  let r := rim.v 0
  let A := deepDiskOrApexGrid_aux_fill D B r
  let M := (deepDiskOrApexGrid_aux_encode P).comp A
  have value {y a z} (fit : deepDiskOrApexGrid_aux_fit P y a z) (e : ↥(deepDiskOrApexGrid_aux_drawn D B)) :
      y (l e) = a (some ((deepDiskOrApexGrid_aux_graph D B).head e).val) -
        a (some ((deepDiskOrApexGrid_aux_graph D B).tail e).val) := by
    obtain ⟨m,hm,k⟩ := hl e
    rw [hm]
    apply deepDiskOrApexGrid_aux_value P fit m
    rw [k]
    exact (deepDiskOrApexGrid_aux_ends D B e).symm
  have grad (p e) : M p (l e) = (deepDiskOrApexGrid_aux_graph D B).gradient (ZMod 2) p e := by
    change deepDiskOrApexGrid_aux_encode P (A p) _ = _
    rw [value (deepDiskOrApexGrid_aux_encoded P (A p))]
    unfold A
    rw [deepDiskOrApexGrid_aux_fillAt,deepDiskOrApexGrid_aux_fillAt]
    rfl
  have all (y) (hy : y ∈ deepDiskOrApexGrid_aux_space P) :
      ∃ p, ∀ e, y (l e) = (deepDiskOrApexGrid_aux_graph D B).gradient (ZMod 2) p e := by
    obtain ⟨a,z,_,fit⟩ := hy
    exact ⟨fun x ↦ a (some x.val),value fit⟩
  have localEq (p s) (h : EqOn p s (range rim.v)) (x) (hx : x ∉ range l) :
      M p x = M s x := by
    have base : A p none = A s none := h (mem_range_self 0)
    have save (u) (hu : u ∉ Deep.nodesIn D (interior B)) : A p (some u) = A s (some u) := by
      by_cases b : u ∈ deepDiskOrApexGrid_aux_nodes D B
      · let v : deepDiskOrApexGrid_aux_nodes D B := ⟨u,b⟩
        have edge : (deepDiskOrApexGrid_aux_drawing D B).atV v ∈ frontier B :=
          (mem_frontier_iff_notMem_interior b.2).mpr (fun k ↦ hu ⟨b.1,k⟩)
        have mem := (DrawingFacts.ring_trace (deepDiskOrApexGrid_aux_drawing D B) rim v).mp (fr.symm.subset edge)
        exact (deepDiskOrApexGrid_aux_fillAt D B r p v).trans ((h mem).trans (deepDiskOrApexGrid_aux_fillAt D B r s v).symm)
      change p (if b : u ∈ deepDiskOrApexGrid_aux_nodes D B then ⟨u,b⟩ else r) =
        s (if b : u ∈ deepDiskOrApexGrid_aux_nodes D B then ⟨u,b⟩ else r)
      rw [dite_eq_right b]
      exact h (mem_range_self 0)
    cases x with
    | inl x => exact deepDiskOrApexGrid_aux_local P D B sel _ _ base save x
    | inr m =>
      obtain ⟨u,v,link⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (deepDiskOrApexGrid_aux_pairSpec P m).2.1
      have off (u v) (e : R.nodeGraph.IsLink (deepDiskOrApexGrid_aux_pair P m) u v) :
          u ∉ Deep.nodesIn D (interior B) := by
        intro inside
        let t : deepDiskOrApexGrid_aux_drawn D B := ⟨_,e.edge_mem,deepDiskOrApexGrid_aux_out D rim poly fr disk e inside.2⟩
        obtain ⟨m',a,b⟩ := hl t
        have eq : m' = m := deepDiskOrApexGrid_aux_pairInj P b
        exact hx ⟨t,a.trans (congrArg Sum.inr eq)⟩
      unfold M
      rw [LinearMap.comp_apply,LinearMap.comp_apply,
        deepDiskOrApexGrid_aux_value P (deepDiskOrApexGrid_aux_encoded P _) m link,deepDiskOrApexGrid_aux_value P (deepDiskOrApexGrid_aux_encoded P _) m link,
        save _ (off _ _ link),save _ (off _ _ link.symm)]
  let _ := deepDiskOrApexGrid_aux_fin P
  obtain ⟨F,f,label,fst,extra⟩ := findingRuralCompassWithApex_aux_extra (deepDiskOrApexGrid_aux_space P) _ _ l M
    (fun p ↦ ⟨A p,0,R.VF.zero_mem,deepDiskOrApexGrid_aux_encoded P _⟩) grad all localEq (deepDiskOrApexGrid_aux_constant P)
  exact ⟨l,F,f,label,hl,fst,extra⟩

end

section

open Set

variable {X : Type} {R : Deep.RuralCompass U E I} (W : Deep.WorkingSquares R)

private theorem deepDiskOrApexGrid_aux_region {S : Deep.Square} (valid : S.Valid W.t) :
    W.M.region W.D (S.expand (-1)).points ⊆ W.M.disk W.D S ∧
    W.M.region W.D S.pointsᶜ ⊆ (W.M.disk W.D S)ᶜ := by
  obtain ⟨s,t,hs,ht,ne,a,b,e⟩ :=
    (squareCycles R W.D W.polygonal W.t W.height W.M _ valid).1
  rw [e]
  exact ⟨a.trans subset_closure,b.trans (GridPathFacts.outSide hs ht ne)⟩

private theorem deepDiskOrApexGrid_aux_mono {A B : Set (ℤ × ℤ)} (sub : A ⊆ B) :
    W.M.region W.D A ⊆ W.M.region W.D B := by
  rintro _ (a|b)
  · obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp a
    exact .inl (mem_iUnion₂.mpr ⟨q,sub hq,h⟩)
  obtain ⟨l,a,h⟩ := mem_iUnion₂.mp b
  obtain ⟨b,h⟩ := mem_iUnion.mp h
  exact .inr (mem_iUnion₂.mpr ⟨l,sub a,mem_iUnion.mpr ⟨sub b,h⟩⟩)

private theorem deepDiskOrApexGrid_aux_gridWidth [Fintype U] {q : deepDiskOrApexGrid_aux_coords R ≃ X}
    (P : deepDiskOrApexGrid_aux_plan R q) [Fintype (deepDiskOrApexGrid_aux_short P)]
    {B : Set Sphere} (l : ↥(deepDiskOrApexGrid_aux_drawn W.D B) ↪ deepDiskOrApexGrid_aux_short P)
    (label : ∀ e, ∃ m : deepDiskOrApexGrid_aux_sig P, l e = .inr m ∧ deepDiskOrApexGrid_aux_pair P m = e.val)
    {S : Deep.Square} (valid : S.Valid W.t) {w : ℕ} (large : (deepDiskOrApexGrid_aux_size w : ℤ) ≤ S.s+1)
    (sub : W.M.region W.D S.points ⊆ B) (A : Set (deepDiskOrApexGrid_aux_short P))
    (keep : ∀ e : ↥(deepDiskOrApexGrid_aux_drawn W.D B), W.D.edge e.val ⊆ W.M.region W.D S.points → l e ∈ A) :
    w < branchWidth (proj (deepDiskOrApexGrid_aux_space P) A) := by
  let Y := deepDiskOrApexGrid_aux_drawn W.D (W.M.region W.D S.points)
  choose a b link using fun e : Y ↦ _root_.Graph.exists_isLink_of_mem_edgeSet e.property.1
  let n := deepDiskOrApexGrid_aux_size w - 1
  have minor := deepDiskOrApexGrid_aux_minor W S valid n (by have := valid.1; unfold n; omega) Y a b link
    (fun e he h ↦ ⟨he,h⟩)
  have incl : Y ⊆ deepDiskOrApexGrid_aux_drawn W.D B := fun _ h ↦ ⟨h.1,h.2.trans sub⟩
  let g := (Set.inclusion incl)
  let f := (⟨g,Set.inclusion_injective _⟩ : Y ↪ deepDiskOrApexGrid_aux_drawn W.D B).trans l
  have val {y p z} (h : deepDiskOrApexGrid_aux_fit P y p z) (e : Y) :
      y (f e) = p (some (a e)) + p (some (b e)) := by
    obtain ⟨m,hm,hpair⟩ := label (g e)
    change y (l (g e)) = _
    rw [hm,← CharTwo.neg_eq (p (some (b e))),← sub_eq_add_neg]
    apply deepDiskOrApexGrid_aux_value P h m
    rw [hpair]
    exact link e
  apply deepDiskOrApexGrid_aux_width _ f a b w n (by unfold n; omega) minor _ _ _ (fun e ↦ keep _ e.property.2)
  · rintro y ⟨p,z,_,h⟩
    exact ⟨p ∘ some,val h⟩
  intro p
  let u := fun x : Option U ↦ Option.elim x 0 p
  obtain ⟨y,fit⟩ := deepDiskOrApexGrid_aux_exists P u 0
  exact ⟨y,⟨u,0,R.VF.zero_mem,fit⟩,val fit⟩

end

section

open Set

variable {X : Type} [Fintype X] [Fintype U] [Fintype I] {R : Deep.RuralCompass U E I}

private theorem deepDiskOrApexGrid_aux_caseA (W : Deep.WorkingSquares R) (V : BinarySpace X)
    (q : deepDiskOrApexGrid_aux_coords R ≃ X) (eq : R.V = V.map (read (ZMod 2) q)) (w : ℕ)
    (S : Deep.Square) (work : W.Working S) (size : 5*(deepDiskOrApexGrid_aux_size w : ℤ)+8 ≤ S.s)
    (clean : deepDiskOrApexGrid_aux_clean W S) : deepDiskOrApexGrid_aux_result V w := by
  obtain ⟨P,rangeP,real,wide⟩ := deepDiskOrApexGrid_aux_setup W S work clean w size V q eq
  let n := deepDiskOrApexGrid_aux_size w
  let B := W.M.disk W.D (S.expand (-2))
  let L := deepDiskOrApexGrid_aux_drawing W.D B
  let T := deepDiskOrApexGrid_aux_ring S n 0
  let Inside := W.M.disk W.D T
  have vs := work.1
  have vc : (S.expand (-1)).Valid W.t := deepDiskOrApexGrid_aux_shrink vs (by norm_num) (by omega)
  have vr : (S.expand (-2)).Valid W.t := deepDiskOrApexGrid_aux_shrink vs (by norm_num) (by omega)
  have vt : T.Valid W.t := by
    unfold T deepDiskOrApexGrid_aux_ring n
    exact deepDiskOrApexGrid_aux_shrink vs (by simp; omega) (by simp; omega)
  have sub : B ⊆ W.M.disk W.D (S.expand (-1)) :=
    (deepDiskOrApexGrid_aux_nesting W (by norm_num) vr vc).trans interior_subset
  have sel : deepDiskOrApexGrid_aux_selected P W.D B := by
    rintro i ⟨u,h,hn,hb⟩
    exact rangeP.symm.subset ⟨u,h,hn,sub hb⟩
  obtain ⟨conn,rim,C,cyc⟩ := deepDiskOrApexGrid_aux_cycles W vs size
  obtain ⟨l,F,ff,label,hl,first,ex⟩ := deepDiskOrApexGrid_aux_extras P W.D B sel W.polygonal rim cyc.1 cyc.2.2.2.1
  let A := l '' {e | L.edge e ⊆ Inside}
  let _ := deepDiskOrApexGrid_aux_fin P
  have hn : 23 ≤ n := by unfold n deepDiskOrApexGrid_aux_size; omega
  refine ⟨deepDiskOrApexGrid_aux_short P,inferInstance,_,_,A,n,le_rfl,wide,real,.inl
    ⟨by omega,_,_,F,inferInstance,inferInstance,ff,_,L,B,rim,C,_,label,conn,cyc,?_,ex⟩,?_,?_⟩
  · simp only [first]
    rfl
  · have s : T.s = S.s - 6 - 4*(n : ℤ) := by
      simp [T,deepDiskOrApexGrid_aux_ring,Deep.Square.expand]; ring
    have big : (n : ℤ) ≤ T.s - 2 := by unfold n at *; omega
    have v := deepDiskOrApexGrid_aux_shrink vt (i := -1) (by norm_num) (by omega)
    have subT : Inside ⊆ B := (deepDiskOrApexGrid_aux_nesting W (by simp; omega) vt vr).trans interior_subset
    have within : W.M.region W.D (T.expand (-1)).points ⊆ Inside := (deepDiskOrApexGrid_aux_region W vt).1
    refine deepDiskOrApexGrid_aux_gridWidth W P l hl v (by change (n : ℤ) ≤ T.s + 2*(-1) + 1; omega)
      (within.trans subT) A ?_
    exact fun e h ↦ ⟨e,h.trans within,rfl⟩
  let Z : Deep.Square := ⟨S.i+3,S.j+3,(n : ℤ)-1⟩
  have ht : 5*(n : ℤ)+8 ≤ S.s := size
  have block : Z.points ⊆ ((S.expand (-2)).expand (-1)).points := by
    simp only [Z,Deep.Square.points,Deep.Square.expand,subset_def,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  have miss : Z.points ⊆ T.pointsᶜ := by
    simp only [T,deepDiskOrApexGrid_aux_ring,Z,Deep.Square.points,Deep.Square.expand,subset_def,mem_compl_iff,
      mem_Icc,Prod.le_def,Fin.val_zero,Nat.cast_zero]
    exact fun _ _ ↦ by omega
  have vz : Z.Valid W.t := by
    refine ⟨by dsimp [Z]; omega,Subset.trans block ?_⟩
    exact (deepDiskOrApexGrid_aux_shrink vr (i := -1) (by norm_num)
      (by simp only [Deep.Square.expand]; omega)).2
  have within := (deepDiskOrApexGrid_aux_mono W block).trans (deepDiskOrApexGrid_aux_region W vr).1
  have outside := (deepDiskOrApexGrid_aux_mono W miss).trans (deepDiskOrApexGrid_aux_region W vt).2
  refine deepDiskOrApexGrid_aux_gridWidth W P l hl vz (by change (n : ℤ) ≤ n-1+1; omega) within Aᶜ ?_
  rintro e h ⟨f,hf,he⟩
  have same := l.injective he
  subst e
  have atEnd := (DrawingFacts.ring_contains L f).1
  exact outside (h atEnd) (hf atEnd)

end

section

open Set Relation

variable {K' : _root_.Graph U E} {S T : Set U} {x y z : U}

private abbrev deepDiskOrApexGrid_aux_route (K' : _root_.Graph U E) (S : Set U) :=
  ReflTransGen (K'.induce S).Adj

private def deepDiskOrApexGrid_aux_joined (K' : _root_.Graph U E) (S : Set U) :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, deepDiskOrApexGrid_aux_route K' S x y

private theorem deepDiskOrApexGrid_aux_back (h : deepDiskOrApexGrid_aux_route K' S x y) : deepDiskOrApexGrid_aux_route K' S y x :=
  GridPathFacts.rev h

private theorem deepDiskOrApexGrid_aux_magnify (h : deepDiskOrApexGrid_aux_route K' S x y) (sub : S ⊆ T) :
    deepDiskOrApexGrid_aux_route K' T x y := by
  induction h with
  | refl => exact .refl
  | tail _ e p =>
    obtain ⟨f,link,a,b⟩ := e
    exact p.tail ⟨f,link,sub a,sub b⟩

private theorem deepDiskOrApexGrid_aux_travel {J : _root_.Graph U E} (incl : J ≤ K') (conn : Deep.Connected J)
    (sub : J.vertexSet ⊆ S) (a : x ∈ J.vertexSet) (b : y ∈ J.vertexSet) :
    deepDiskOrApexGrid_aux_route K' S x y := by
  obtain ⟨P,rfl,rfl⟩ := conn.2 x a y b
  exact GridPathFacts.along P (deepDiskOrApexGrid_aux_route K' S P.first) .refl (fun i ih ↦
    ih.tail ⟨P.edge i,incl.2 (P.follows i),sub (P.mem _),sub (P.mem _)⟩) (Fin.last _)

private theorem deepDiskOrApexGrid_aux_deepPath (h : deepDiskOrApexGrid_aux_route K' S x y) (hx : x ∈ S) (sub : S ⊆ K'.vertexSet) :
    ∃ P : Deep.GraphPath K', P.first = x ∧ P.last = y ∧ P.vertices ⊆ S := by
  obtain ⟨P,a,b⟩ := GridPathFacts.path (G := K'.induce S) hx h
  refine ⟨⟨P.length,P.vertex,P.edge,fun i ↦ sub (P.mem i),fun i ↦ (P.follows i).1⟩,a,b,?_⟩
  rintro _ ⟨i,rfl⟩
  exact P.mem i

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R}

private theorem deepDiskOrApexGrid_aux_flapWalk {A : I} (sub : (R.flap A).vertexSet ⊆ S)
    (a : x ∈ (R.flap A).vertexSet) (b : y ∈ (R.flap A).vertexSet) :
    deepDiskOrApexGrid_aux_route R.K S x y :=
  deepDiskOrApexGrid_aux_travel (R.rural.subgraph A) ((flapsAndNodes R).2.2.2.2 A).1 sub a b

private theorem deepDiskOrApexGrid_aux_hullWalk [Fintype U] [Fintype I] (W : Deep.WorkingSquares R)
    (D : Deep.Square) (hd : D.Valid W.t) :
    deepDiskOrApexGrid_aux_joined R.K (R.hull (Deep.nodesIn W.D (W.M.disk W.D D))) := by
  let B := W.M.disk W.D D
  let N := deepDiskOrApexGrid_aux_nodes W.D B
  let H := R.hull (Deep.nodesIn W.D B)
  obtain ⟨A,_,tr⟩ := deepDiskOrApexGrid_aux_boundaryTrace W B D hd Subset.rfl
  have conn := deepDiskOrApexGrid_aux_patchConn W D hd A tr
  have run (a b : N) : deepDiskOrApexGrid_aux_route R.K H a.val b.val := by
    have w := (conn.2 a trivial b trivial).2.2
    induction w with
    | refl => exact .refl
    | @tail c d _ step ih =>
      obtain ⟨_,_,e,_,he⟩ := step
      have link : R.nodeGraph.IsLink e.val c.val d.val := by
        rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b]
        · exact deepDiskOrApexGrid_aux_ends _ _ _
        exact (deepDiskOrApexGrid_aux_ends _ _ _).symm
      obtain ⟨hc,hd,_⟩ := deepDiskOrApexGrid_aux_endsAt link
      exact ih.trans (deepDiskOrApexGrid_aux_flapWalk (A := e.val.1) (fun _ h ↦
        mem_iUnion₂.mpr ⟨_,⟨c.val,hc,c.property⟩,h⟩) hc.1 hd.1)
  have access (x) (hx : x ∈ H) : ∃ a : N, deepDiskOrApexGrid_aux_route R.K H x a.val := by
    obtain ⟨i,⟨a,ha,na⟩,hi⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨a,na⟩,deepDiskOrApexGrid_aux_flapWalk (A := i) (fun _ h ↦
      mem_iUnion₂.mpr ⟨i,⟨a,ha,na⟩,h⟩) hi ha.1⟩
  obtain ⟨a,_⟩ := conn.1
  have hn : a.val ∈ R.nodes := a.property.1
  obtain ⟨i,ha⟩ := mem_iUnion.mp hn
  refine ⟨⟨a.val,mem_iUnion₂.mpr ⟨i,⟨a.val,ha,a.property⟩,ha.1⟩⟩,?_⟩
  intro x hx y hy
  obtain ⟨u,hu⟩ := access x hx
  obtain ⟨v,hv⟩ := access y hy
  exact hu.trans ((run u v).trans (deepDiskOrApexGrid_aux_back hv))

private theorem deepDiskOrApexGrid_aux_Qsub (B : Deep.CaseB W) (k : Fin (3*B.n)) :
    (W.M.Q (B.square k.val)).vertexSet ⊆ B.fenceVertices k := by
  rintro x ⟨e,he,hx⟩
  have link := hx.isLink_other
  have h : (W.M.Q (B.square k.val)).IsLink e x _ :=
    ⟨⟨he,link⟩,⟨e,he,hx⟩,⟨e,he,link.inc_right⟩⟩
  exact mem_iUnion₂.mpr ⟨e.1,⟨e,h.edge_mem,rfl⟩,(deepDiskOrApexGrid_aux_endsAt link).1.1⟩

end

section

open Set Deep
open scoped Sym2

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R}

private lemma deepDiskOrApexGrid_aux_edgeOff {G Q : _root_.Graph U E} (D : Deep.Drawing G)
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
  obtain ⟨u, hu, _, h⟩ := D.meets e he.edge_mem f (_root_.Graph.IsSubgraph.edgeSet_mono hQ hfQ)
    (by rintro rfl; contradiction) z ⟨hz, hw⟩
  exact avoid u hu h

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W)

private theorem deepDiskOrApexGrid_aux_fconn [Fintype U] [Fintype I] (k : Fin (3*B.n)) :
    deepDiskOrApexGrid_aux_joined R.K (B.fenceVertices k) := by
  let S := B.square k.val
  let Q := W.M.Q S
  let D := W.M.disk W.D S
  let L := deepDiskOrApexGrid_aux_drawing W.D D
  let F := B.fenceVertices k
  have val := (GridPathFacts.fwork B k).1.1
  obtain ⟨A,_,tr⟩ := deepDiskOrApexGrid_aux_boundaryTrace W D S val Subset.rfl
  have sub := GridPathFacts.sub W.M S
  have edge (i) : (A.e i).val ∈ Q.edgeSet := by
    have link := deepDiskOrApexGrid_aux_ends W.D D (A.e i)
    obtain ⟨p,_,inj,a,b,eq⟩ := DrawingFacts.param (deepDiskOrApexGrid_aux_arcEdge W.D link)
    have h : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    have mem : p (1/2) ∈ W.D.edge (A.e i).val := eq.subset ⟨_,h,rfl⟩
    by_contra off
    refine deepDiskOrApexGrid_aux_edgeOff W.D sub link off ⟨mem,?_⟩ (tr.subset (mem_iUnion.mpr ⟨i,mem⟩))
    rw [← a,← b]
    rintro (ha|hb)
    · have := inj h (left_mem_Icc.mpr zero_le_one) ha
      norm_num at this
    have := inj h (right_mem_Icc.mpr zero_le_one) (mem_singleton_iff.mp hb)
    norm_num at this
  have walk (i) : deepDiskOrApexGrid_aux_route R.K F (A.v 0).val (A.v i).val := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ j ih =>
      have hj : (deepDiskOrApexGrid_aux_graph W.D D).joins (A.e j.castSucc) (A.v j.castSucc) (A.v j.succ) := by
        simpa [next] using A.joins j.castSucc
      have link : R.nodeGraph.IsLink (A.e j.castSucc).val (A.v j.castSucc).val (A.v j.succ).val := by
        rcases hj with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b]
        · exact deepDiskOrApexGrid_aux_ends _ _ _
        exact (deepDiskOrApexGrid_aux_ends _ _ _).symm
      obtain ⟨ha,hb,_⟩ := deepDiskOrApexGrid_aux_endsAt link
      exact ih.trans (deepDiskOrApexGrid_aux_flapWalk (A := (A.e j.castSucc).val.1)
        (fun _ h ↦ mem_iUnion₂.mpr ⟨_,⟨_,edge j.castSucc,rfl⟩,h⟩) ha.1 hb.1)
  have reach (x) (hx : x ∈ F) : deepDiskOrApexGrid_aux_route R.K F (A.v 0).val x := by
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
    obtain ⟨u,hu,hq⟩ := GridPathFacts.fend W hi
    let y : deepDiskOrApexGrid_aux_nodes W.D D := ⟨u,GridPathFacts.fboundary W val hq⟩
    have hy : L.atV y ∈ A.trace L := tr.symm.subset (.inl ⟨u,hq,rfl⟩)
    obtain ⟨j,hj⟩ := (DrawingFacts.ring_trace L A y).mp hy
    have hw := walk j
    rw [hj] at hw
    exact hw.trans (deepDiskOrApexGrid_aux_flapWalk (A := i) (fun _ h ↦ mem_iUnion₂.mpr ⟨i,hi,h⟩) hu.1 mem)
  obtain ⟨x,hx,_⟩ := deepDiskOrApexGrid_aux_nonempty W S val
  exact ⟨⟨x,deepDiskOrApexGrid_aux_Qsub B k hx⟩,fun a ha b hb ↦ (deepDiskOrApexGrid_aux_back (reach a ha)).trans (reach b hb)⟩

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W)

private def deepDiskOrApexGrid_aux_indexF (i : ℕ) : Fin (3*B.n) :=
  ⟨3*B.n - max i 1,by have := B.positive; omega⟩

private def deepDiskOrApexGrid_aux_gate (i : ℕ) := B.fenceVertices (deepDiskOrApexGrid_aux_indexF B i)

private def deepDiskOrApexGrid_aux_start (i : ℕ) := if i = 0 then R.H.C ∪ W.reserved.vertexSet else deepDiskOrApexGrid_aux_gate B i

private def deepDiskOrApexGrid_aux_allowed (i : ℕ) := {x | ∀ j, i < j → j ≤ 3*B.n → x ∉ deepDiskOrApexGrid_aux_gate B j}

private def deepDiskOrApexGrid_aux_access (x : U) (i : ℕ) :=
  i = 3*B.n ∨ x ∈ deepDiskOrApexGrid_aux_allowed B i ∧ ∃ y ∈ deepDiskOrApexGrid_aux_start B i, y ∈ deepDiskOrApexGrid_aux_allowed B i ∧
    deepDiskOrApexGrid_aux_route R.K (deepDiskOrApexGrid_aux_allowed B i) y x

private theorem deepDiskOrApexGrid_aux_existsLevel (x : U) : ∃ i, deepDiskOrApexGrid_aux_access B x i := ⟨_,.inl rfl⟩

private def deepDiskOrApexGrid_aux_level (x : U) := Nat.find (deepDiskOrApexGrid_aux_existsLevel B x)

private theorem deepDiskOrApexGrid_aux_leLevel {x i} (h : deepDiskOrApexGrid_aux_access B x i) : deepDiskOrApexGrid_aux_level B x ≤ i :=
  Nat.find_min' (deepDiskOrApexGrid_aux_existsLevel B x) h

private theorem deepDiskOrApexGrid_aux_cap (x : U) : deepDiskOrApexGrid_aux_level B x ≤ 3*B.n := deepDiskOrApexGrid_aux_leLevel B (.inl rfl)

private theorem deepDiskOrApexGrid_aux_below {x i} (eq : deepDiskOrApexGrid_aux_level B x = i) (lt : i < 3*B.n) :
    x ∈ deepDiskOrApexGrid_aux_allowed B i ∧ ∃ y ∈ deepDiskOrApexGrid_aux_start B i, y ∈ deepDiskOrApexGrid_aux_allowed B i ∧
      deepDiskOrApexGrid_aux_route R.K (deepDiskOrApexGrid_aux_allowed B i) y x := by
  subst i
  exact (Nat.find_spec (deepDiskOrApexGrid_aux_existsLevel B x)).resolve_left lt.ne

private theorem deepDiskOrApexGrid_aux_gateLevel {i} (lo : 1 ≤ i) (hi : i ≤ 3*B.n)
    {x} (mem : x ∈ deepDiskOrApexGrid_aux_gate B i) : deepDiskOrApexGrid_aux_level B x = i := by
  have ok : x ∈ deepDiskOrApexGrid_aux_allowed B i := by
    intro j hj h
    have ne : deepDiskOrApexGrid_aux_indexF B i ≠ deepDiskOrApexGrid_aux_indexF B j := by
      intro e
      have := congrArg Fin.val e
      simp only [deepDiskOrApexGrid_aux_indexF] at this
      omega
    exact disjoint_left.mp ((caseBFenceDisjointness B).1 ne) mem
  apply le_antisymm (deepDiskOrApexGrid_aux_leLevel B (.inr ⟨ok,x,by simpa [deepDiskOrApexGrid_aux_start,show i ≠ 0 by omega] using mem,
    ok,.refl⟩))
  by_contra! lt
  exact (deepDiskOrApexGrid_aux_below B rfl (lt.trans_le hi)).1 i lt hi mem

private theorem deepDiskOrApexGrid_aux_zeroLevel {x} (mem : x ∈ R.H.C) : deepDiskOrApexGrid_aux_level B x = 0 := by
  have ok : x ∈ deepDiskOrApexGrid_aux_allowed B 0 :=
    fun j _ _ ↦ disjoint_right.mp ((caseBFenceDisjointness B).2.1 (deepDiskOrApexGrid_aux_indexF B j)) mem
  exact Nat.eq_zero_of_le_zero (deepDiskOrApexGrid_aux_leLevel B (.inr
    ⟨ok,x,by simpa [deepDiskOrApexGrid_aux_start] using (Or.inl mem : x ∈ R.H.C ∪ W.reserved.vertexSet),ok,.refl⟩))

private theorem deepDiskOrApexGrid_aux_sep (univ : R.K.vertexSet = Set.univ) {i j x y T}
    (ij : i < j) (bound : j < 3*B.n) (seed : x ∈ deepDiskOrApexGrid_aux_start B i)
    (inside : y ∈ compassVertices W.D (interior (W.M.disk W.D (B.square (deepDiskOrApexGrid_aux_indexF B j).val))))
    (mem : y ∈ T) (walk : deepDiskOrApexGrid_aux_route R.K T x y) :
    (T ∩ deepDiskOrApexGrid_aux_gate B j).Nonempty := by
  let k := deepDiskOrApexGrid_aux_indexF B j
  have pos : 1 ≤ k.val := by simp only [k,deepDiskOrApexGrid_aux_indexF]; omega
  have work := (GridPathFacts.fwork B k).1
  have out : x ∈ compassVertices W.D (W.M.disk W.D (B.square k.val))ᶜ := by
    unfold deepDiskOrApexGrid_aux_start at seed
    split at seed
    · rcases seed with c|r
      · exact (caseBFencePositions B k pos).2 c
      exact (reservedGrid W).2.2.2.2 _ work r
    have lt : k < deepDiskOrApexGrid_aux_indexF B i := by
      simp only [k,deepDiskOrApexGrid_aux_indexF,Fin.mk_lt_mk]
      omega
    exact ((caseBFencePositions B k pos).1 _).1 lt seed
  obtain ⟨P,a,b,sub⟩ := deepDiskOrApexGrid_aux_deepPath (deepDiskOrApexGrid_aux_back walk) mem (by rw [univ]; exact subset_univ _)
  obtain ⟨z,hz,hq⟩ := separationInTheCompass R W.D W.polygonal W.t W.height W.M _ work.1 P
    (a.symm ▸ inside) (b.symm ▸ out)
  exact ⟨z,sub hz,deepDiskOrApexGrid_aux_Qsub B k hq⟩

private theorem deepDiskOrApexGrid_aux_orderF {j k} (lo : 1 ≤ j) (lt : j < k) (hi : k ≤ 3*B.n) :
    deepDiskOrApexGrid_aux_gate B k ⊆ compassVertices W.D
      (interior (W.M.disk W.D (B.square (deepDiskOrApexGrid_aux_indexF B j).val))) := by
  have pos : 1 ≤ (deepDiskOrApexGrid_aux_indexF B j).val := by simp only [deepDiskOrApexGrid_aux_indexF]; omega
  apply ((caseBFencePositions B _ pos).1 _).2
  simp only [deepDiskOrApexGrid_aux_indexF,Fin.mk_lt_mk]
  omega

private theorem deepDiskOrApexGrid_aux_keep (all : R.K.vertexSet = univ) {x} (hx : x ∈ W.reserved.vertexSet) :
    deepDiskOrApexGrid_aux_level B x ≤ 1 := by
  have seed : x ∈ deepDiskOrApexGrid_aux_start B 0 := by simp [deepDiskOrApexGrid_aux_start,hx]
  by_cases h : x ∈ deepDiskOrApexGrid_aux_gate B 1
  · exact (deepDiskOrApexGrid_aux_gateLevel B le_rfl (by have := B.positive; omega) h).le
  have good : x ∈ deepDiskOrApexGrid_aux_allowed B 0 := by
    intro j lo hi mem
    have gt : 1 < j := by
      by_contra! he
      obtain rfl : j = 1 := by omega
      contradiction
    obtain ⟨y,h1,h2⟩ := deepDiskOrApexGrid_aux_sep B all (T := {x}) (j := 1) (by decide) (by omega) seed
      (deepDiskOrApexGrid_aux_orderF B le_rfl gt hi mem) rfl .refl
    exact h ((mem_singleton_iff.mp h1) ▸ h2)
  exact (deepDiskOrApexGrid_aux_leLevel B (.inr ⟨good,x,seed,good,.refl⟩)).trans (by decide)

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W)

private theorem deepDiskOrApexGrid_aux_adjoin {x y} (adj : R.K.Adj x y) (h : deepDiskOrApexGrid_aux_level B x < 3*B.n)
    (ok : y ∈ deepDiskOrApexGrid_aux_allowed B (deepDiskOrApexGrid_aux_level B x)) : deepDiskOrApexGrid_aux_level B y ≤ deepDiskOrApexGrid_aux_level B x := by
  obtain ⟨hx,z,hz,hz',p⟩ := deepDiskOrApexGrid_aux_below B rfl h
  obtain ⟨e,he⟩ := adj
  exact deepDiskOrApexGrid_aux_leLevel B (.inr ⟨ok,z,hz,hz',p.tail ⟨e,he,hx,ok⟩⟩)

private theorem deepDiskOrApexGrid_aux_advance (all : R.K.vertexSet = univ) {x y} (adj : R.K.Adj x y)
    (h : deepDiskOrApexGrid_aux_level B x < 3*B.n) :
    deepDiskOrApexGrid_aux_level B y ≤ deepDiskOrApexGrid_aux_level B x ∨ y ∈ deepDiskOrApexGrid_aux_gate B (deepDiskOrApexGrid_aux_level B x+1) := by
  by_cases ok : y ∈ deepDiskOrApexGrid_aux_allowed B (deepDiskOrApexGrid_aux_level B x)
  · exact .inl (deepDiskOrApexGrid_aux_adjoin B adj h ok)
  unfold deepDiskOrApexGrid_aux_allowed at ok
  simp only [mem_ofPred_eq,not_forall,not_not] at ok
  obtain ⟨j,lo,hi,m⟩ := ok
  right
  by_cases eq : j = deepDiskOrApexGrid_aux_level B x + 1
  · exact eq ▸ m
  have gt : deepDiskOrApexGrid_aux_level B x + 1 < j := by omega
  obtain ⟨hx,z,hz,_,p⟩ := deepDiskOrApexGrid_aux_below B rfl h
  let T := insert y (deepDiskOrApexGrid_aux_allowed B (deepDiskOrApexGrid_aux_level B x))
  obtain ⟨e,he⟩ := adj
  have w : deepDiskOrApexGrid_aux_route R.K T z y :=
    (deepDiskOrApexGrid_aux_magnify p (subset_insert _ _)).tail ⟨e,he,.inr hx,.inl rfl⟩
  obtain ⟨v,hv,hv'⟩ := deepDiskOrApexGrid_aux_sep B all (Nat.lt_succ_self _) (by omega) hz
    (deepDiskOrApexGrid_aux_orderF B (by omega) gt hi m) (mem_insert _ _) w
  rcases hv with rfl|hv
  · exact hv'
  exact (hv _ (by omega) (by omega) hv').elim

private theorem deepDiskOrApexGrid_aux_lipschitz (all : R.K.vertexSet = univ) {x y} (adj : R.K.Adj x y) :
    deepDiskOrApexGrid_aux_level B y ≤ deepDiskOrApexGrid_aux_level B x + 1 := by
  by_cases h : deepDiskOrApexGrid_aux_level B x < 3*B.n
  · rcases deepDiskOrApexGrid_aux_advance B all adj h with a|m
    · omega
    exact (deepDiskOrApexGrid_aux_gateLevel B (by omega) h m).le
  exact (deepDiskOrApexGrid_aux_cap B y).trans (by omega)

private theorem deepDiskOrApexGrid_aux_levelConn [Fintype U] [Fintype I] (all : R.K.vertexSet = univ)
    {i} (lo : 1 ≤ i) (hi : i < 3*B.n) : deepDiskOrApexGrid_aux_joined R.K {x | deepDiskOrApexGrid_aux_level B x = i} := by
  let T := {x | deepDiskOrApexGrid_aux_level B x = i}
  have sub : deepDiskOrApexGrid_aux_gate B i ⊆ T := fun _ ↦ deepDiskOrApexGrid_aux_gateLevel B lo hi.le
  have reach {x} (hx : x ∈ T) : ∃ z ∈ deepDiskOrApexGrid_aux_gate B i, deepDiskOrApexGrid_aux_route R.K T z x := by
    obtain ⟨_,z,hz,hz',p⟩ := deepDiskOrApexGrid_aux_below B hx hi
    rw [deepDiskOrApexGrid_aux_start,ite_eq_right (show i ≠ 0 by omega)] at hz
    induction p with
    | refl => exact ⟨z,hz,.refl⟩
    | @tail a b path step ih =>
      by_cases hb : b ∈ deepDiskOrApexGrid_aux_gate B i
      · exact ⟨b,hb,.refl⟩
      obtain ⟨e,he,ha,_⟩ := step
      have up : deepDiskOrApexGrid_aux_level B a ≤ i := deepDiskOrApexGrid_aux_leLevel B (.inr
        ⟨ha,z,by rw [deepDiskOrApexGrid_aux_start,ite_eq_right (show i ≠ 0 by omega)]; exact hz,hz',path⟩)
      have same : a ∈ T := by
        apply up.antisymm
        change deepDiskOrApexGrid_aux_level B b = i at hx
        rcases deepDiskOrApexGrid_aux_advance B all (x := a) (y := b) ⟨e,he⟩ (by omega) with h|m
        · omega
        have eq := deepDiskOrApexGrid_aux_gateLevel B (by omega) (by omega) m
        rw [← hx,eq] at hb
        contradiction
      obtain ⟨v,hv,r⟩ := ih same ha
      exact ⟨v,hv,r.tail ⟨e,he,same,hx⟩⟩
  obtain ⟨⟨v,hv⟩,conn⟩ := deepDiskOrApexGrid_aux_fconn B (deepDiskOrApexGrid_aux_indexF B i)
  refine ⟨⟨v,sub hv⟩,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,p⟩ := reach hx
  obtain ⟨b,hb,q⟩ := reach hy
  exact (deepDiskOrApexGrid_aux_back p).trans ((deepDiskOrApexGrid_aux_magnify (conn a ha b hb) sub).trans q)

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W)

private def deepDiskOrApexGrid_aux_innerZone := {x | deepDiskOrApexGrid_aux_level B x = 3*B.n ∧ x ∉ deepDiskOrApexGrid_aux_gate B (3*B.n)}

private theorem deepDiskOrApexGrid_aux_beyond {S D : Deep.Square}
    (val : S.Valid W.t) (exp : (S.expand 2).Valid W.t) (dest : D.Valid W.t)
    (big : (S.expand 3).points ⊆ D.points) :
    let X := R.hull (nodesIn W.D (W.M.disk W.D S))
    X ⊆ compassVertices W.D (interior (W.M.disk W.D D)) ∧
    Disjoint X (R.hull (W.M.Q D).vertexSet) := by
  have sub : (S.expand 2).points ⊆ (D.expand (-1)).points := by
    have a := big (show ((S.expand 3).i,(S.expand 3).j) ∈ (S.expand 3).points by
      have := val.1
      simp only [Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
      omega)
    have b := big (show (S.i+S.s+3,S.j+S.s+3) ∈ (S.expand 3).points by
      have := val.1
      simp only [Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
      omega)
    intro x hx
    simp only [Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def] at a b hx ⊢
    omega
  have nest := ((squareCycles R W.D W.polygonal W.t W.height W.M _ dest).2.2.1 _ exp).1 sub
  have h := squareCycles R W.D W.polygonal W.t W.height W.M _ val
  have far := h.2.2.2.2.2 exp
  have within : W.M.disk W.D S ⊆ interior (W.M.disk W.D D) := by
    refine Subset.trans ?_ nest
    apply Subset.trans _ interior_subset
    apply ((squareCycles R W.D W.polygonal W.t W.height W.M _ exp).2.2.1 _ val).1
    simp only [subset_def,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  refine ⟨?_,far.2.1 _ Subset.rfl _ ((far.2.2.2 _ dest).2 big)⟩
  intro x hx
  obtain ⟨i,⟨y,hy,ny,py⟩,hi⟩ := mem_iUnion₂.mp hx
  by_cases hn : x ∈ R.nodes
  · have a := (flapsAndNodes R).2.1 x hn i hi
    refine .inl ⟨hn,nest ?_⟩
    by_contra out
    exact disjoint_left.mp (far.2.1 _ Subset.rfl _ Subset.rfl) hx
      (mem_iUnion₂.mpr ⟨i,⟨x,a,hn,out⟩,hi⟩)
  exact .inr ⟨(R.rural.subgraph i).1 hi,hn,i,hi,y,hy,within py⟩

private theorem deepDiskOrApexGrid_aux_before (k : Fin (3*B.n)) (hk : 0 < k.val) :
    B.fenceVertices k ⊆ compassVertices W.D (W.M.disk W.D (B.square 0))ᶜ := by
  have a := GridPathFacts.fwork B ⟨0,by omega⟩
  have d := (deepDiskOrApexGrid_aux_beyond (W := W) (S := B.square 0) a.1.1 a.2 (GridPathFacts.fwork B k).1.1
    (by
      simp only [subset_def,CaseB.square,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
      exact fun _ _ ↦ by omega)).2.mono_right (GridPathFacts.fhull B k)
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
  have out (y) (hy : y ∈ R.nd i) : W.D.pos y ∉ W.M.disk W.D (B.square 0) :=
    fun p ↦ disjoint_right.mp d hx (mem_iUnion₂.mpr ⟨i,⟨y,hy,mem_iUnion.mpr ⟨i,hy⟩,p⟩,h⟩)
  by_cases hn : x ∈ R.nodes
  · exact .inl ⟨hn,out x ((flapsAndNodes R).2.1 x hn i h)⟩
  obtain ⟨y,hy,_⟩ := GridPathFacts.fend W hi
  exact .inr ⟨(R.rural.subgraph i).1 h,hn,i,h,y,hy,out y hy⟩

private theorem deepDiskOrApexGrid_aux_deepIn (all : R.K.vertexSet = univ)
    {S : Deep.Square} (val : S.Valid W.t) (exp : (S.expand 2).Valid W.t)
    (big : (S.expand 3).points ⊆ (B.square 0).points) :
    R.hull (nodesIn W.D (W.M.disk W.D S)) ⊆ deepDiskOrApexGrid_aux_innerZone B := by
  have pos := B.positive
  let k : Fin (3*B.n) := ⟨0,by omega⟩
  have work : W.Working (B.square 0) := (GridPathFacts.fwork B k).1
  have hg : deepDiskOrApexGrid_aux_gate B (3*B.n) = B.fenceVertices k := by
    unfold deepDiskOrApexGrid_aux_gate
    congr 1
    exact Fin.ext (by simp only [k,deepDiskOrApexGrid_aux_indexF]; omega)
  obtain ⟨within,dis⟩ := deepDiskOrApexGrid_aux_beyond (W := W) val exp work.1 big
  intro x hx
  refine ⟨(deepDiskOrApexGrid_aux_cap B x).antisymm ?_,hg.symm ▸ disjoint_left.mp (dis.mono_right (GridPathFacts.fhull B k)) hx⟩
  by_contra! lt
  obtain ⟨hx',z,hz,_,p⟩ := deepDiskOrApexGrid_aux_below B rfl lt
  have out : z ∈ compassVertices W.D (W.M.disk W.D (B.square 0))ᶜ := by
    unfold deepDiskOrApexGrid_aux_start at hz
    split at hz
    · rcases hz with h|h
      · exact (workingSquarePerimeter W).2 _ work |>.1 h
      exact (reservedGrid W).2.2.2.2 _ work h
    exact deepDiskOrApexGrid_aux_before B (deepDiskOrApexGrid_aux_indexF B (deepDiskOrApexGrid_aux_level B x)) (by simp only [deepDiskOrApexGrid_aux_indexF]; omega) hz
  obtain ⟨P,a,b,sub⟩ := deepDiskOrApexGrid_aux_deepPath (deepDiskOrApexGrid_aux_back p) hx' (by rw [all]; exact subset_univ _)
  obtain ⟨u,hu,hq⟩ := separationInTheCompass R W.D W.polygonal W.t W.height W.M _ work.1 P
    (a.symm ▸ within hx) (b.symm ▸ out)
  exact sub hu _ lt le_rfl (hg.symm ▸ deepDiskOrApexGrid_aux_Qsub B k hq)

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W) {m : ℕ}

private structure deepDiskOrApexGrid_aux_branches (m : ℕ) where
  X : GridPoint m → Set U
  small : ∀ i, X i ⊆ deepDiskOrApexGrid_aux_innerZone B
  conn : ∀ i, deepDiskOrApexGrid_aux_joined R.K (X i)
  dis : Pairwise fun i j ↦ Disjoint (X i) (X j)
  spans : ∀ e, Deep.Joined R.K (X ((grid m).tail e)) (X ((grid m).head e))
  contact : ∀ i, ∃ e, (R.apexEnd e).val ∈ X (i,0)
  lane : Fin (m+1) → Set U
  sep : Pairwise fun i j ↦ Disjoint (lane i) (lane j)
  only : ∀ i p x, x ∈ lane i → x ∈ X p → p = (i,0)
  up : ∀ i, ∃ x ∈ lane i, deepDiskOrApexGrid_aux_level B x = 2*B.n ∧ ∃ y ∈ X (i,0),
    y ∈ lane i ∧ deepDiskOrApexGrid_aux_route R.K (lane i) x y

private def deepDiskOrApexGrid_aux_patch (W : WorkingSquares R) (D : Set (ℤ × ℤ)) : Set U :=
  ⋃ q : Index W.t, ⋃ _ : q.val ∈ D, (W.M.X q).vertexSet

private theorem deepDiskOrApexGrid_aux_box (W : WorkingSquares R) {a b : ℤ × ℤ} (le : a ≤ b)
    (sub : Icc a b ⊆ Icc (1,1) (W.t,W.t)) : deepDiskOrApexGrid_aux_joined R.K (deepDiskOrApexGrid_aux_patch W (Icc a b)) := by
  let D := Icc a b
  let T := deepDiskOrApexGrid_aux_patch W D
  let q₀ : Index W.t := ⟨a,sub (left_mem_Icc.mpr le)⟩
  obtain ⟨z,hz⟩ := (W.M.connected q₀).1
  have incl (q : Index W.t) (h : q.val ∈ D) : (W.M.X q).vertexSet ⊆ T :=
    fun _ hx ↦ mem_iUnion₂.mpr ⟨q,h,hx⟩
  have run (q : Index W.t) (h : q.val ∈ D) : ∀ y ∈ (W.M.X q).vertexSet, deepDiskOrApexGrid_aux_route R.K T z y := by
    suffices aux : ∀ n : ℕ, ∀ u : Index W.t, u.val ∈ D →
        u.val.1 + u.val.2 ≤ a.1 + a.2 + n →
        ∀ y ∈ (W.M.X u).vertexSet, deepDiskOrApexGrid_aux_route R.K T z y by
      exact aux (q.val.1+q.val.2-a.1-a.2).toNat q h (by omega)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu len y hy
      have within {l r} (hl : l ∈ (W.M.X u).vertexSet) (hr : r ∈ (W.M.X u).vertexSet) :=
        deepDiskOrApexGrid_aux_travel (W.M.subgraph u) (W.M.connected u) (incl u hu) hl hr
      by_cases eq : u = q₀
      · subst u
        exact within hz hy
      have ne : u.val ≠ a := fun e ↦ eq (Subtype.ext e)
      have aa := hu
      simp only [D,mem_Icc,Prod.le_def] at aa
      rw [Ne,Prod.ext_iff] at ne
      have pn : 0 < n := by omega
      obtain ⟨v,hv,step,less⟩ : ∃ v ∈ D, (u.val = v + (1,0) ∨ u.val = v + (0,1)) ∧
          v.1+v.2 ≤ a.1+a.2+↑(n-1 : ℕ) := by
        by_cases hl : a.1 < u.val.1
        · refine ⟨(u.val.1-1,u.val.2),?_,.inl ?_,?_⟩ <;>
            simp [D,Prod.le_def] <;> omega
        refine ⟨(u.val.1,u.val.2-1),?_,.inr ?_,?_⟩ <;>
          simp [D,Prod.le_def] <;> omega
      let l : GridLink W.t := ⟨⟨v,sub hv⟩,u,step⟩
      obtain ⟨x,hx,t,ht,e⟩ := W.M.joins l
      have w := ih (n-1) (by omega) l.q hv less x hx
      exact (w.tail ⟨_,e,incl l.q hv hx,incl u hu ht⟩).trans (within ht hy)
  have toAll (y) (hy : y ∈ T) : deepDiskOrApexGrid_aux_route R.K T z y := by
    obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp hy
    exact run q hq y h
  exact ⟨⟨z,incl q₀ (left_mem_Icc.mpr le) hz⟩,fun _ x _ y ↦
    (deepDiskOrApexGrid_aux_back (toAll _ x)).trans (toAll _ y)⟩

private theorem deepDiskOrApexGrid_aux_xhull (W : WorkingSquares R) (q : Index W.t) :
    (W.M.X q).vertexSet ⊆ R.hull (W.M.Y q).vertexSet := by
  rw [W.M.vertices]
  exact ((projectionsAndHulls R).2.2.2.1 _ (W.M.subgraph q)
    (W.M.connected q) (W.M.hasNode q)).2.2.1

private theorem deepDiskOrApexGrid_aux_subPatch (W : WorkingSquares R) {D : Set (ℤ × ℤ)} {S : Deep.Square}
    (val : S.Valid W.t) (sub : D ⊆ (S.expand (-1)).points) :
    deepDiskOrApexGrid_aux_patch W D ⊆ R.hull (nodesIn W.D (W.M.disk W.D S)) := by
  intro v h
  obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp h
  obtain ⟨i,⟨y,hy,ny⟩,hi⟩ := mem_iUnion₂.mp (deepDiskOrApexGrid_aux_xhull W q hx)
  refine mem_iUnion₂.mpr ⟨i,⟨y,hy,(W.M.nodeSubgraph q).1 ny,?_⟩,hi⟩
  exact (deepDiskOrApexGrid_aux_region W val).1 (.inl (mem_iUnion₂.mpr ⟨q,sub hq,.inl ⟨_,ny,rfl⟩⟩))

private theorem deepDiskOrApexGrid_aux_awayPatch (W : WorkingSquares R) {D : Set (ℤ × ℤ)} {S : Deep.Square}
    (val : S.Valid W.t) (exp : (S.expand 2).Valid W.t) (dis : Disjoint D (S.expand 2).points) :
    Disjoint (deepDiskOrApexGrid_aux_patch W D) (R.hull (nodesIn W.D (W.M.disk W.D S))) := by
  have far := (squareCycles R W.D W.polygonal W.t W.height W.M _ val).2.2.2.2.2 exp
  apply disjoint_left.mpr
  intro x hx
  obtain ⟨q,hq,hy⟩ := mem_iUnion₂.mp hx
  exact disjoint_right.mp (far.2.1 _ Subset.rfl _ (far.2.2.1 q (disjoint_left.mp dis hq)))
    (deepDiskOrApexGrid_aux_xhull W q hy)

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W) {m : ℕ}

private def deepDiskOrApexGrid_aux_core := (B.square 0).expand (-3)

private def deepDiskOrApexGrid_aux_tile (p : GridPoint m) : Deep.Square :=
  ⟨(B.square 0).i + 12 + p.2.val * (B.τ + 12 : ℤ),
   (B.square 0).j + 12 + p.1.val * (B.τ + 12 : ℤ),B.τ⟩

private def deepDiskOrApexGrid_aux_boxOf (S : Deep.Square) :=
  Icc (S.i-5,S.j-5) (S.i+S.s+6,S.j+S.s+6)

private def deepDiskOrApexGrid_aux_column (i : Fin (m+1)) :=
  let T := deepDiskOrApexGrid_aux_tile B (i,0)
  Icc ((B.square B.n).i-1,T.j) (T.i,T.j)

private theorem deepDiskOrApexGrid_aux_coreValid :
    (deepDiskOrApexGrid_aux_core B).Valid W.t ∧ ((deepDiskOrApexGrid_aux_core B).expand 2).Valid W.t ∧
    ((deepDiskOrApexGrid_aux_core B).expand 3).points ⊆ (B.square 0).points ∧
    ((deepDiskOrApexGrid_aux_core B).expand 3).points ⊆ (B.square B.n).points := by
  have pos := B.positive
  have v : (B.square 0).Valid W.t := (GridPathFacts.fwork B ⟨0,by omega⟩).1.1
  have size : 12 ≤ (B.square 0).s := by
    simp [CaseB.square,Deep.Square.expand]
    positivity
  refine ⟨deepDiskOrApexGrid_aux_shrink v (by norm_num) (by omega),⟨?_,?_⟩,?_,?_⟩
  · simp only [deepDiskOrApexGrid_aux_core,Deep.Square.expand]; omega
  · apply Subset.trans _ v.2
    simp only [subset_def,deepDiskOrApexGrid_aux_core,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  all_goals
    simp only [subset_def,deepDiskOrApexGrid_aux_core,CaseB.square,Deep.Square.points,Deep.Square.expand,
      mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega

private theorem deepDiskOrApexGrid_aux_fitTile (eq : B.n = m+1) (p : GridPoint m) :
    let S := deepDiskOrApexGrid_aux_tile B p
    W.Working S ∧ (S.expand 2).Valid W.t ∧ S.points ⊆ ((deepDiskOrApexGrid_aux_core B).expand (-1)).points ∧
      deepDiskOrApexGrid_aux_boxOf S ⊆ ((deepDiskOrApexGrid_aux_core B).expand (-1)).points := by
  let S := deepDiskOrApexGrid_aux_tile B p
  have h := B.side
  have gap (i : Fin (m+1)) : (i.val : ℤ) * (B.τ+12) + (B.τ+12) ≤ (B.n : ℤ)*(B.τ+12) := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have v := gap p.1
  have u := gap p.2
  have hp : (0:ℤ) ≤ p.1.val * (B.τ+12 : ℤ) := by positivity
  have hq : (0:ℤ) ≤ p.2.val * (B.τ+12 : ℤ) := by positivity
  have box : deepDiskOrApexGrid_aux_boxOf S ⊆ ((deepDiskOrApexGrid_aux_core B).expand (-1)).points := by
    intro x hx
    simp only [S,deepDiskOrApexGrid_aux_boxOf,deepDiskOrApexGrid_aux_tile,deepDiskOrApexGrid_aux_core,CaseB.square,Deep.Square.points,Deep.Square.expand,
      mem_Icc,Prod.le_def,Nat.cast_zero,mul_zero,sub_zero,add_zero] at hx ⊢
    omega
  have a : S.points ⊆ (S.expand 2).points := by
    simp only [subset_def,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  have b : (S.expand 2).points ⊆ deepDiskOrApexGrid_aux_boxOf S := by
    simp only [subset_def,deepDiskOrApexGrid_aux_boxOf,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  have c : ((deepDiskOrApexGrid_aux_core B).expand (-1)).points ⊆ (B.square 0).points := by
    simp only [subset_def,deepDiskOrApexGrid_aux_core,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  have ok : W.Working (B.square 0) := (GridPathFacts.fwork B ⟨0,by omega⟩).1
  have incl := b.trans (box.trans c)
  have sz : 2 ≤ S.s := by change (2:ℤ) ≤ B.τ; omega
  exact ⟨⟨⟨sz,(a.trans incl).trans ok.1.2⟩,(a.trans incl).trans ok.2⟩,
    ⟨by change 2 ≤ S.s + 2*2; omega,incl.trans ok.1.2⟩,a.trans (b.trans box),box⟩

private theorem deepDiskOrApexGrid_aux_pitch {i j : Fin (m+1)} (lt : i < j) :
    i.val * (B.τ+12 : ℤ) + (B.τ+12) ≤ j.val * (B.τ+12 : ℤ) := by
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private theorem deepDiskOrApexGrid_aux_apart {p q : GridPoint m} (ne : p ≠ q) :
    Disjoint (deepDiskOrApexGrid_aux_boxOf (deepDiskOrApexGrid_aux_tile B p)) (deepDiskOrApexGrid_aux_boxOf (deepDiskOrApexGrid_aux_tile B q)) := by
  apply disjoint_left.mpr
  intro x a b
  simp only [deepDiskOrApexGrid_aux_boxOf,deepDiskOrApexGrid_aux_tile,mem_Icc,Prod.le_def] at a b
  apply ne
  exact Prod.ext (le_antisymm (le_of_not_gt fun h ↦ by have := deepDiskOrApexGrid_aux_pitch B h; omega)
    (le_of_not_gt fun h ↦ by have := deepDiskOrApexGrid_aux_pitch B h; omega))
    (le_antisymm (le_of_not_gt fun h ↦ by have := deepDiskOrApexGrid_aux_pitch B h; omega)
    (le_of_not_gt fun h ↦ by have := deepDiskOrApexGrid_aux_pitch B h; omega))

private theorem deepDiskOrApexGrid_aux_columnOff (i : Fin (m+1)) (p : GridPoint m) (ne : p ≠ (i,0)) :
    Disjoint (deepDiskOrApexGrid_aux_column B i) (deepDiskOrApexGrid_aux_boxOf (deepDiskOrApexGrid_aux_tile B p)) := by
  apply disjoint_left.mpr
  intro x a b
  simp only [deepDiskOrApexGrid_aux_column,deepDiskOrApexGrid_aux_boxOf,deepDiskOrApexGrid_aux_tile,mem_Icc,Prod.le_def] at a b
  apply ne
  rw [Prod.ext_iff]
  change p.1 = i ∧ p.2 = 0
  refine And.intro (le_antisymm (le_of_not_gt fun h ↦ by have := deepDiskOrApexGrid_aux_pitch B h; omega)
    (le_of_not_gt fun h ↦ by have := deepDiskOrApexGrid_aux_pitch B h; omega)) ?_
  by_contra h
  have lt : (0 : Fin (m+1)) < p.2 := Fin.pos_iff_ne_zero.mpr h
  have := deepDiskOrApexGrid_aux_pitch B lt
  omega

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W) {m : ℕ}

private def deepDiskOrApexGrid_aux_group (p : GridPoint m) :=
  deepDiskOrApexGrid_aux_patch W (deepDiskOrApexGrid_aux_boxOf (deepDiskOrApexGrid_aux_tile B p)) ∪ R.hull (nodesIn W.D (W.M.disk W.D (deepDiskOrApexGrid_aux_tile B p)))

private theorem deepDiskOrApexGrid_aux_boxes (eq : B.n = m+1) (p : GridPoint m) :
    deepDiskOrApexGrid_aux_boxOf (deepDiskOrApexGrid_aux_tile B p) ⊆ Icc (1,1) (W.t,W.t) := by
  have a := (deepDiskOrApexGrid_aux_fitTile B eq p).2.2.2
  have b := (deepDiskOrApexGrid_aux_coreValid B).1.2
  refine a.trans (Subset.trans ?_ (b.trans ?_))
  · simp only [subset_def,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  simp only [subset_def,mem_Icc,Prod.le_def]
  exact fun _ _ ↦ by omega

private theorem deepDiskOrApexGrid_aux_boxSub (S : Deep.Square) : (S.expand 2).points ⊆ deepDiskOrApexGrid_aux_boxOf S := by
  simp only [subset_def,deepDiskOrApexGrid_aux_boxOf,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
  exact fun _ _ ↦ by omega

private theorem deepDiskOrApexGrid_aux_patches {A D : Set (ℤ × ℤ)} (dis : Disjoint A D) :
    Disjoint (deepDiskOrApexGrid_aux_patch W A) (deepDiskOrApexGrid_aux_patch W D) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp hx
  obtain ⟨q,hq,h'⟩ := mem_iUnion₂.mp hy
  exact disjoint_left.mp (W.M.disjoint (show p ≠ q from fun e ↦ disjoint_left.mp dis hp
    (e.symm ▸ hq))) h h'

private theorem deepDiskOrApexGrid_aux_away (eq : B.n = m+1) {p : GridPoint m} {A : Set (ℤ × ℤ)}
    (dis : Disjoint A (deepDiskOrApexGrid_aux_boxOf (deepDiskOrApexGrid_aux_tile B p))) :
    Disjoint (deepDiskOrApexGrid_aux_patch W A) (deepDiskOrApexGrid_aux_group B p) := by
  have h := deepDiskOrApexGrid_aux_fitTile B eq p
  exact disjoint_union_right.mpr ⟨deepDiskOrApexGrid_aux_patches dis,
    deepDiskOrApexGrid_aux_awayPatch W h.1.1 h.2.1 (dis.mono_right (deepDiskOrApexGrid_aux_boxSub _))⟩

private theorem deepDiskOrApexGrid_aux_groups (eq : B.n = m+1) :
    Pairwise fun p q : GridPoint m ↦ Disjoint (deepDiskOrApexGrid_aux_group B p) (deepDiskOrApexGrid_aux_group B q) := by
  intro p q ne
  have dis := deepDiskOrApexGrid_aux_apart B ne
  have hp := deepDiskOrApexGrid_aux_fitTile B eq p
  have hq := deepDiskOrApexGrid_aux_fitTile B eq q
  have far := (squareCycles R W.D W.polygonal W.t W.height W.M _ hp.1.1).2.2.2.2.2 hp.2.1
  have d : Disjoint (deepDiskOrApexGrid_aux_tile B q).points ((deepDiskOrApexGrid_aux_tile B p).expand 2).points := by
    refine dis.symm.mono ?_ (deepDiskOrApexGrid_aux_boxSub _)
    simp only [subset_def,Deep.Square.points,deepDiskOrApexGrid_aux_boxOf,mem_Icc,Prod.le_def]
    exact fun _ _ ↦ by omega
  refine disjoint_union_left.mpr ⟨deepDiskOrApexGrid_aux_away B eq dis,disjoint_union_right.mpr ⟨?_,?_⟩⟩
  · exact ((deepDiskOrApexGrid_aux_away B eq dis.symm).symm).mono_left subset_union_right
  exact far.2.1 _ Subset.rfl _ ((far.2.2.2 _ hq.1.1).1 d)

private theorem deepDiskOrApexGrid_aux_together [Fintype U] [Fintype I] (eq : B.n = m+1) (p : GridPoint m) :
    deepDiskOrApexGrid_aux_joined R.K (deepDiskOrApexGrid_aux_group B p) := by
  let S := deepDiskOrApexGrid_aux_tile B p
  have hv := (deepDiskOrApexGrid_aux_fitTile B eq p).1.1
  have sz : 2 ≤ S.s := hv.1
  have conn : deepDiskOrApexGrid_aux_joined R.K (deepDiskOrApexGrid_aux_patch W (deepDiskOrApexGrid_aux_boxOf S)) :=
    deepDiskOrApexGrid_aux_box W (by simp only [Prod.le_def]; omega) (deepDiskOrApexGrid_aux_boxes B eq p)
  have joined := deepDiskOrApexGrid_aux_hullWalk W S hv
  have h : (S.i+1,S.j+1) ∈ deepDiskOrApexGrid_aux_boxOf S := by
    simp only [deepDiskOrApexGrid_aux_boxOf,mem_Icc,Prod.le_def]; omega
  let q : Index W.t := ⟨_,deepDiskOrApexGrid_aux_boxes B eq p h⟩
  obtain ⟨x,hx,nx⟩ := W.M.hasNode q
  have u : x ∈ deepDiskOrApexGrid_aux_patch W (deepDiskOrApexGrid_aux_boxOf S) := mem_iUnion₂.mpr ⟨q,h,hx⟩
  have v : x ∈ R.hull (nodesIn W.D (W.M.disk W.D S)) := by
    apply deepDiskOrApexGrid_aux_subPatch W (S := S) hv (D := {(S.i+1,S.j+1)}) _ (mem_iUnion₂.mpr ⟨q,rfl,hx⟩)
    simp only [singleton_subset_iff,Deep.Square.points,Deep.Square.expand,mem_Icc,Prod.le_def]
    omega
  have run (y) (hy : y ∈ deepDiskOrApexGrid_aux_group B p) : deepDiskOrApexGrid_aux_route R.K (deepDiskOrApexGrid_aux_group B p) x y := by
    rcases hy with hy|hy
    · exact deepDiskOrApexGrid_aux_magnify (conn.2 x u y hy) subset_union_left
    exact deepDiskOrApexGrid_aux_magnify (joined.2 x v y hy) subset_union_right
  exact ⟨⟨x,.inl u⟩,fun y a z b ↦ (deepDiskOrApexGrid_aux_back (run y a)).trans (run z b)⟩

private theorem deepDiskOrApexGrid_aux_small (all : R.K.vertexSet = univ) (eq : B.n = m+1) (p : GridPoint m) :
    deepDiskOrApexGrid_aux_group B p ⊆ deepDiskOrApexGrid_aux_innerZone B ∩
      compassVertices W.D (interior (W.M.disk W.D (B.square B.n))) := by
  obtain ⟨v,e,b,c⟩ := deepDiskOrApexGrid_aux_coreValid B
  have h := deepDiskOrApexGrid_aux_fitTile B eq p
  have pos := B.positive
  have val : (B.square B.n).Valid W.t := (GridPathFacts.fwork B ⟨B.n,by omega⟩).1.1
  refine Subset.trans ?_ (subset_inter (deepDiskOrApexGrid_aux_deepIn B all v e b) (deepDiskOrApexGrid_aux_beyond v e val c).1)
  refine union_subset (deepDiskOrApexGrid_aux_subPatch W v h.2.2.2) ?_
  have nest := ((squareCycles R W.D W.polygonal W.t W.height W.M _ v).2.2.1 _ h.1.1).1 h.2.2.1
  intro x hx
  obtain ⟨i,⟨y,hy,hn,hd⟩,hi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,⟨y,hy,hn,interior_subset (nest hd)⟩,hi⟩

end

section

open Set Deep

variable {R : Deep.RuralCompass U E I} {W : WorkingSquares R} (B : CaseB W) {m : ℕ}

private theorem deepDiskOrApexGrid_aux_span (eq : B.n = m+1) (e : GridEdge m) :
    Deep.Joined R.K (deepDiskOrApexGrid_aux_group B ((grid m).tail e)) (deepDiskOrApexGrid_aux_group B ((grid m).head e)) := by
  let p := (grid m).tail e
  let q := (grid m).head e
  let S := deepDiskOrApexGrid_aux_tile B p
  let T := deepDiskOrApexGrid_aux_tile B q
  have step : (T.i = S.i ∧ T.j = S.j+S.s+12) ∨ (T.i = S.i+S.s+12 ∧ T.j = S.j) := by
    cases e with
    | inl e =>
      left
      simp [T,S,deepDiskOrApexGrid_aux_tile,p,q,grid]
      ring
    | inr e =>
      right
      simp [T,S,deepDiskOrApexGrid_aux_tile,p,q,grid]
      ring
  have hs : 0 ≤ S.s := Int.natCast_nonneg _
  have ht : 0 ≤ T.s := Int.natCast_nonneg _
  obtain ⟨x,hx,y,hy,g⟩ : ∃ x ∈ deepDiskOrApexGrid_aux_boxOf S, ∃ y ∈ deepDiskOrApexGrid_aux_boxOf T,
      y = x+(1,0) ∨ y = x+(0,1) := by
    rcases step with ⟨a,b⟩|⟨a,b⟩
    · refine ⟨(S.i,S.j+S.s+6),?_,_,?_,.inr rfl⟩ <;>
        simp [deepDiskOrApexGrid_aux_boxOf,Prod.le_def] <;> omega
    refine ⟨(S.i+S.s+6,S.j),?_,_,?_,.inl rfl⟩ <;>
      simp [deepDiskOrApexGrid_aux_boxOf,Prod.le_def] <;> omega
  let l : GridLink W.t := ⟨⟨x,deepDiskOrApexGrid_aux_boxes B eq p hx⟩,⟨y,deepDiskOrApexGrid_aux_boxes B eq q hy⟩,g⟩
  obtain ⟨u,hu,v,hv,link⟩ := W.M.joins l
  exact ⟨u,.inl (mem_iUnion₂.mpr ⟨l.q,hx,hu⟩),v,.inl (mem_iUnion₂.mpr ⟨l.q',hy,hv⟩),
    _,link⟩

private theorem deepDiskOrApexGrid_aux_up (all : R.K.vertexSet = univ) (eq : B.n = m+1) (i : Fin (m+1)) :
    let L := deepDiskOrApexGrid_aux_patch W (deepDiskOrApexGrid_aux_column B i)
    ∃ x ∈ L, deepDiskOrApexGrid_aux_level B x = 2*B.n ∧ ∃ y ∈ deepDiskOrApexGrid_aux_group B (i,0),
      y ∈ L ∧ deepDiskOrApexGrid_aux_route R.K L x y := by
  let S := B.square B.n
  let T := deepDiskOrApexGrid_aux_tile B (i,0)
  let L := deepDiskOrApexGrid_aux_patch W (deepDiskOrApexGrid_aux_column B i)
  have pos := B.positive
  have hv : S.Valid W.t := (GridPathFacts.fwork B ⟨B.n,by omega⟩).1.1
  have sz : 2 ≤ T.s := (deepDiskOrApexGrid_aux_fitTile B eq (i,0)).1.1.1
  have ht : (T.i,T.j) ∈ deepDiskOrApexGrid_aux_boxOf T := by simp [deepDiskOrApexGrid_aux_boxOf,Prod.le_def]; omega
  have endOK := deepDiskOrApexGrid_aux_boxes B eq (i,0) ht
  have lo : S.i-1 ≤ T.i := by
    simp [S,T,deepDiskOrApexGrid_aux_tile,CaseB.square,Deep.Square.expand]; omega
  have bound : 2 ≤ S.i := by
    have a := hv.1
    have : (S.i,S.j) ∈ S.points := by simp [Deep.Square.points,Prod.le_def]; omega
    exact (hv.2 this).1.1
  have le : (S.i-1,T.j) ≤ (T.i,T.j) := ⟨lo,le_rfl⟩
  have sub : deepDiskOrApexGrid_aux_column B i ⊆ Icc (1,1) (W.t,W.t) := by
    intro p hp
    exact ⟨⟨le_trans (show 1 ≤ S.i-1 by omega) hp.1.1,le_trans endOK.1.2 hp.1.2⟩,
      le_trans hp.2 endOK.2⟩
  let a : Index W.t := ⟨_,sub (left_mem_Icc.mpr le)⟩
  let b : Index W.t := ⟨(T.i,T.j),endOK⟩
  obtain ⟨z,hz,nz⟩ := W.M.hasNode a
  obtain ⟨y,hy,_⟩ := W.M.hasNode b
  have zL : z ∈ L := mem_iUnion₂.mpr ⟨a,left_mem_Icc.mpr le,hz⟩
  have yL : y ∈ L := mem_iUnion₂.mpr ⟨b,right_mem_Icc.mpr le,hy⟩
  have yX : y ∈ deepDiskOrApexGrid_aux_group B (i,0) := .inl (mem_iUnion₂.mpr ⟨b,ht,hy⟩)
  have outside : z ∈ compassVertices W.D (W.M.disk W.D S)ᶜ := by
    have ha : a.val ∉ S.points := fun h ↦ (show ¬ S.i ≤ S.i-1 by omega) h.1.1
    have mem : z ∈ (W.M.Y a).vertexSet := by rw [W.M.vertices]; exact ⟨hz,nz⟩
    exact .inl ⟨nz,(deepDiskOrApexGrid_aux_region W hv).2 (.inl (mem_iUnion₂.mpr ⟨a,ha,.inl ⟨z,mem,rfl⟩⟩))⟩
  have conn := (deepDiskOrApexGrid_aux_box W le sub).2
  obtain ⟨P,py,pz,subP⟩ := deepDiskOrApexGrid_aux_deepPath (conn y yL z zL) yL (by rw [all]; exact subset_univ _)
  obtain ⟨x,hx,hq⟩ := separationInTheCompass R W.D W.polygonal W.t W.height W.M _ hv P
    (py.symm ▸ (deepDiskOrApexGrid_aux_small B all eq _ yX).2) (pz.symm ▸ outside)
  have xL := subP hx
  refine ⟨x,xL,deepDiskOrApexGrid_aux_gateLevel B (by omega) (by omega) ?_,y,yX,yL,conn x xL y yL⟩
  have hi : deepDiskOrApexGrid_aux_indexF B (2*B.n) = ⟨B.n,by omega⟩ := Fin.ext (by simp only [deepDiskOrApexGrid_aux_indexF]; omega)
  rw [deepDiskOrApexGrid_aux_gate,hi]
  exact deepDiskOrApexGrid_aux_Qsub B _ hq

private def deepDiskOrApexGrid_aux_make [Fintype U] [Fintype I] (all : R.K.vertexSet = univ)
    (eq : B.n = m+1) : deepDiskOrApexGrid_aux_branches B m where
  X := deepDiskOrApexGrid_aux_group B
  small p x h := (deepDiskOrApexGrid_aux_small B all eq p h).1
  conn := deepDiskOrApexGrid_aux_together B eq
  dis := deepDiskOrApexGrid_aux_groups B eq
  spans := deepDiskOrApexGrid_aux_span B eq
  contact i := by
    obtain ⟨A,ha,e,he⟩ := B.near _ (deepDiskOrApexGrid_aux_fitTile B eq (i,0)).1 le_rfl
    exact ⟨e,.inr (mem_iUnion₂.mpr ⟨A,ha,he⟩)⟩
  lane i := deepDiskOrApexGrid_aux_patch W (deepDiskOrApexGrid_aux_column B i)
  sep := by
    intro i j ne
    apply deepDiskOrApexGrid_aux_patches
    apply disjoint_left.mpr
    intro x a b
    simp only [deepDiskOrApexGrid_aux_column,deepDiskOrApexGrid_aux_tile,mem_Icc,Prod.le_def] at a b
    rcases lt_or_gt_of_ne ne with h|h <;> have := deepDiskOrApexGrid_aux_pitch B h <;> omega
  only i p _ h k := by
    by_contra ne
    exact disjoint_left.mp (deepDiskOrApexGrid_aux_away B eq (deepDiskOrApexGrid_aux_columnOff B i p ne)) h k
  up := deepDiskOrApexGrid_aux_up B all eq

end

section

open Set

variable (R : Deep.RuralCompass U E I)

private abbrev deepDiskOrApexGrid_aux_edgesAll := ↥R.K.edgeSet ⊕ Fin R.apexEdges

private def deepDiskOrApexGrid_aux_ordinary : Graph U R.K.edgeSet where
  tail e := (_root_.Graph.exists_isLink_of_mem_edgeSet e.property).choose
  head e := (_root_.Graph.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose

private theorem deepDiskOrApexGrid_aux_linkAll (e : R.K.edgeSet) :
    R.K.IsLink e.val ((deepDiskOrApexGrid_aux_ordinary R).tail e) ((deepDiskOrApexGrid_aux_ordinary R).head e) :=
  (_root_.Graph.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose_spec

private def deepDiskOrApexGrid_aux_full : Graph (Option U) (deepDiskOrApexGrid_aux_edgesAll R) :=
  addApex (deepDiskOrApexGrid_aux_ordinary R) (fun i ↦ (R.apexEnd i).val)

private theorem deepDiskOrApexGrid_aux_pairAll {x y} (adj : R.K.Adj x y) :
    ∃ e : R.K.edgeSet, (deepDiskOrApexGrid_aux_full R).joins (.inl e) (some x) (some y) := by
  obtain ⟨e,h⟩ := adj
  refine ⟨⟨e,h.edge_mem⟩,?_⟩
  exact ((deepDiskOrApexGrid_aux_linkAll R ⟨e,h.edge_mem⟩).eq_and_eq_or_eq_and_eq h).imp
    (fun a ↦ ⟨congrArg some a.1,congrArg some a.2⟩)
    (fun a ↦ ⟨congrArg some a.1,congrArg some a.2⟩)

private theorem deepDiskOrApexGrid_aux_transfer {S : Set U} {A : Set (deepDiskOrApexGrid_aux_edgesAll R)} {Z : Set (Option U)}
    (small : ∀ x ∈ S, some x ∈ Z)
    (edges : ∀ e, (deepDiskOrApexGrid_aux_full R).tail e ∈ some '' S → (deepDiskOrApexGrid_aux_full R).head e ∈ some '' S → e ∈ A)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (w : deepDiskOrApexGrid_aux_route R.K S x y) :
    (deepDiskOrApexGrid_aux_full R).reaches Z A (some x) (some y) := by
  refine ⟨small _ hx,small _ hy,?_⟩
  clear hy
  induction w with
  | refl => exact .refl
  | @tail a b _ step ih =>
    obtain ⟨e,he,ha,hb⟩ := step
    obtain ⟨f,hf⟩ := deepDiskOrApexGrid_aux_pairAll R ⟨e,he⟩
    refine ih.tail ⟨small _ ha,small _ hb,_,edges _ ?_ ?_,hf⟩
    · rcases hf with h|h
      · exact ⟨_,ha,h.1.symm⟩
      exact ⟨_,hb,h.1.symm⟩
    rcases hf with h|h
    · exact ⟨_,hb,h.2.symm⟩
    exact ⟨_,ha,h.2.symm⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R} (B : Deep.CaseB W)

private def deepDiskOrApexGrid_aux_lift (x : Option U) := x.elim 0 (deepDiskOrApexGrid_aux_level B)

private def deepDiskOrApexGrid_aux_ext : Set (Option U) := (some '' deepDiskOrApexGrid_aux_innerZone B)ᶜ

private def deepDiskOrApexGrid_aux_inside : Set (deepDiskOrApexGrid_aux_edgesAll R) := ((deepDiskOrApexGrid_aux_full R).induced (deepDiskOrApexGrid_aux_ext B))ᶜ

private def deepDiskOrApexGrid_aux_middle : Set (Option U) := some '' deepDiskOrApexGrid_aux_gate B (3*B.n)

private def deepDiskOrApexGrid_aux_left : Set (Option U) := insert none {x | deepDiskOrApexGrid_aux_lift B x = 3*B.n}

private theorem deepDiskOrApexGrid_aux_some (x : U) : some x ∈ deepDiskOrApexGrid_aux_ext B ↔ x ∉ deepDiskOrApexGrid_aux_innerZone B := by
  simp [deepDiskOrApexGrid_aux_ext]

private theorem deepDiskOrApexGrid_aux_outLower {x} (h : deepDiskOrApexGrid_aux_level B x < 3*B.n) : some x ∈ deepDiskOrApexGrid_aux_ext B :=
  (deepDiskOrApexGrid_aux_some B x).mpr fun a ↦ h.ne a.1

private theorem deepDiskOrApexGrid_aux_split (all : R.K.vertexSet = univ) :
    deepDiskOrApexGrid_aux_left B ∪ deepDiskOrApexGrid_aux_ext B = univ ∧ deepDiskOrApexGrid_aux_left B ∩ deepDiskOrApexGrid_aux_ext B = insert none (deepDiskOrApexGrid_aux_middle B) ∧
    deepDiskOrApexGrid_aux_inside B ⊆ (deepDiskOrApexGrid_aux_full R).induced (deepDiskOrApexGrid_aux_left B) := by
  have pos := B.positive
  have step {x y} (adj : R.K.Adj x y) (h : x ∈ deepDiskOrApexGrid_aux_innerZone B) : deepDiskOrApexGrid_aux_level B y = 3*B.n := by
    by_contra ne
    have lt := lt_of_le_of_ne (deepDiskOrApexGrid_aux_cap B y) ne
    rcases deepDiskOrApexGrid_aux_advance B all adj.symm lt with le|m
    · exact lt.not_ge (h.1 ▸ le)
    have eq := deepDiskOrApexGrid_aux_gateLevel B (by omega) lt m
    exact h.2 ((eq.symm.trans h.1) ▸ m)
  refine ⟨eq_univ_of_forall ?_,?_,?_⟩
  · rintro (_|x)
    · exact .inl (.inl rfl)
    by_cases h : x ∈ deepDiskOrApexGrid_aux_innerZone B
    · exact .inl (.inr h.1)
    exact .inr ((deepDiskOrApexGrid_aux_some B x).mpr h)
  · ext x
    cases x with
    | none => simp [deepDiskOrApexGrid_aux_left,deepDiskOrApexGrid_aux_ext]
    | some x =>
      have h : x ∈ deepDiskOrApexGrid_aux_gate B (3*B.n) → deepDiskOrApexGrid_aux_level B x = 3*B.n :=
        deepDiskOrApexGrid_aux_gateLevel B (by omega) le_rfl
      simp [deepDiskOrApexGrid_aux_left,deepDiskOrApexGrid_aux_lift,deepDiskOrApexGrid_aux_middle,deepDiskOrApexGrid_aux_some,deepDiskOrApexGrid_aux_innerZone]
      tauto
  rintro (e|e) he
  · let a := (deepDiskOrApexGrid_aux_ordinary R).tail e
    let b := (deepDiskOrApexGrid_aux_ordinary R).head e
    have adj : R.K.Adj a b := ⟨_,deepDiskOrApexGrid_aux_linkAll R e⟩
    have m : a ∈ deepDiskOrApexGrid_aux_innerZone B ∨ b ∈ deepDiskOrApexGrid_aux_innerZone B := by
      by_contra! h
      exact he ⟨(deepDiskOrApexGrid_aux_some _ _).mpr h.1,(deepDiskOrApexGrid_aux_some _ _).mpr h.2⟩
    rcases m with h|h
    · exact ⟨.inr h.1,.inr (step adj h)⟩
    exact ⟨.inr (step adj.symm h),.inr h.1⟩
  · have h : (R.apexEnd e).val ∈ deepDiskOrApexGrid_aux_innerZone B := by
      by_contra m
      exact he ⟨by change none ∈ deepDiskOrApexGrid_aux_ext B; simp [deepDiskOrApexGrid_aux_ext],(deepDiskOrApexGrid_aux_some _ _).mpr m⟩
    exact ⟨.inl rfl,.inr h.1⟩

private theorem deepDiskOrApexGrid_aux_levels [Fintype U] [Fintype I] (all : R.K.vertexSet = univ) :
    levels (deepDiskOrApexGrid_aux_full R) (deepDiskOrApexGrid_aux_inside B) (deepDiskOrApexGrid_aux_ext B) (deepDiskOrApexGrid_aux_middle B) none (deepDiskOrApexGrid_aux_lift B) B.n := by
  have pos := B.positive
  refine ⟨(deepDiskOrApexGrid_aux_fconn B (deepDiskOrApexGrid_aux_indexF B (3*B.n))).1.image some,by simp [deepDiskOrApexGrid_aux_middle],?_,?_,?_⟩
  · rintro (_|x) h
    · exact (h.2 rfl).elim
    have m := (deepDiskOrApexGrid_aux_some B x).mp h.1
    refine ⟨deepDiskOrApexGrid_aux_cap B x,?_⟩
    simp only [deepDiskOrApexGrid_aux_middle,mem_image,Option.some.injEq,exists_eq_right]
    exact ⟨deepDiskOrApexGrid_aux_gateLevel B (by omega) le_rfl,fun e ↦ by by_contra bad; exact m ⟨e,bad⟩⟩
  · intro i lo hi
    let S := {x | deepDiskOrApexGrid_aux_level B x = i}
    obtain ⟨⟨x,hx⟩,conn⟩ := deepDiskOrApexGrid_aux_levelConn B all lo hi
    have sub (y) (hy : y ∈ S) : some y ∈ deepDiskOrApexGrid_aux_ext B :=
      deepDiskOrApexGrid_aux_outLower B (lt_of_eq_of_lt hy hi)
    refine ⟨⟨some x,⟨sub _ hx,by simp⟩,hx⟩,?_⟩
    rintro (_|u) a (_|v) b
    · exact (a.1.2 rfl).elim
    · exact (a.1.2 rfl).elim
    · exact (b.1.2 rfl).elim
    refine deepDiskOrApexGrid_aux_transfer R (S := S) (Z := {x ∈ deepDiskOrApexGrid_aux_ext B \ {none} | deepDiskOrApexGrid_aux_lift B x = i})
      (A := (deepDiskOrApexGrid_aux_inside B)ᶜ) (fun y hy ↦ ⟨⟨sub y hy,by simp⟩,hy⟩) ?_ a.2 b.2
      (conn u a.2 v b.2)
    rintro e ⟨y,hy,ey⟩ ⟨z,hz,ez⟩ h
    exact h ⟨ey ▸ sub y hy,ez ▸ sub z hz⟩
  rintro (e|e) _ h _
  · have adj : R.K.Adj _ _ := ⟨_,deepDiskOrApexGrid_aux_linkAll R e⟩
    have l := deepDiskOrApexGrid_aux_lipschitz B all adj
    have r := deepDiskOrApexGrid_aux_lipschitz B all adj.symm
    change Nat.dist (deepDiskOrApexGrid_aux_level B ((deepDiskOrApexGrid_aux_ordinary R).tail e)) (deepDiskOrApexGrid_aux_level B ((deepDiskOrApexGrid_aux_ordinary R).head e)) ≤ 1
    unfold Nat.dist
    omega
  exact (h rfl).elim

end

section

open Set

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R} {B : Deep.CaseB W}
  {m : ℕ} (J : deepDiskOrApexGrid_aux_branches B m)

private def deepDiskOrApexGrid_aux_rep (i : GridPoint m) : Option U := some (J.conn i).1.choose

private def deepDiskOrApexGrid_aux_fold (x : Option U) : Option U :=
  if h : ∃ i, x ∈ some '' J.X i then deepDiskOrApexGrid_aux_rep J h.choose else x

private def deepDiskOrApexGrid_aux_contract := {e | ∃ i, e ∈ (deepDiskOrApexGrid_aux_full R).induced (some '' J.X i)}

private def deepDiskOrApexGrid_aux_after : Graph (Option U) (deepDiskOrApexGrid_aux_edgesAll R) :=
  ⟨deepDiskOrApexGrid_aux_fold J ∘ (deepDiskOrApexGrid_aux_full R).tail,deepDiskOrApexGrid_aux_fold J ∘ (deepDiskOrApexGrid_aux_full R).head⟩

private theorem deepDiskOrApexGrid_aux_repIn (i : GridPoint m) : deepDiskOrApexGrid_aux_rep J i ∈ some '' J.X i :=
  ⟨_,(J.conn i).1.choose_spec,rfl⟩

private theorem deepDiskOrApexGrid_aux_unique {x i j} (h : x ∈ some '' J.X i) (g : x ∈ some '' J.X j) : i = j := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,e⟩ := g
  cases e
  by_contra ne
  exact disjoint_left.mp (J.dis ne) hx hy

private theorem deepDiskOrApexGrid_aux_folded {x i} (h : x ∈ some '' J.X i) : deepDiskOrApexGrid_aux_fold J x = deepDiskOrApexGrid_aux_rep J i := by
  have p : ∃ i, x ∈ some '' J.X i := ⟨i,h⟩
  rw [deepDiskOrApexGrid_aux_fold,dite_eq_left p,deepDiskOrApexGrid_aux_unique J p.choose_spec h]

private theorem deepDiskOrApexGrid_aux_offExt {x i} (h : x ∈ some '' J.X i) : x ∉ deepDiskOrApexGrid_aux_ext B := by
  rintro a
  exact a (image_mono (J.small i) h)

private theorem deepDiskOrApexGrid_aux_fixed {x} (h : x ∈ deepDiskOrApexGrid_aux_ext B) : deepDiskOrApexGrid_aux_fold J x = x := by
  unfold deepDiskOrApexGrid_aux_fold
  split
  · rename_i he
    exact (deepDiskOrApexGrid_aux_offExt J he.choose_spec h).elim
  rfl

private theorem deepDiskOrApexGrid_aux_none : deepDiskOrApexGrid_aux_fold J none = none :=
  deepDiskOrApexGrid_aux_fixed J (by simp [deepDiskOrApexGrid_aux_ext])

private def deepDiskOrApexGrid_aux_points : GridPoint m ↪ Option U :=
  ⟨deepDiskOrApexGrid_aux_rep J,fun i j e ↦ deepDiskOrApexGrid_aux_unique J (deepDiskOrApexGrid_aux_repIn J i) (e.symm ▸ deepDiskOrApexGrid_aux_repIn J j)⟩

private theorem deepDiskOrApexGrid_aux_unused {e} (h : (deepDiskOrApexGrid_aux_after J).tail e ≠ (deepDiskOrApexGrid_aux_after J).head e) :
    e ∉ deepDiskOrApexGrid_aux_contract J := by
  rintro ⟨i,a,b⟩
  exact h ((deepDiskOrApexGrid_aux_folded J a).trans (deepDiskOrApexGrid_aux_folded J b).symm)

private theorem deepDiskOrApexGrid_aux_contraction :
    deepDiskOrApexGrid_aux_contract J ⊆ deepDiskOrApexGrid_aux_inside B ∧ contracted (deepDiskOrApexGrid_aux_full R) (deepDiskOrApexGrid_aux_contract J) (deepDiskOrApexGrid_aux_ext B) (deepDiskOrApexGrid_aux_fold J) := by
  have move (x : Option U) : (deepDiskOrApexGrid_aux_full R).reaches univ (deepDiskOrApexGrid_aux_contract J) x (deepDiskOrApexGrid_aux_fold J x) := by
    by_cases h : ∃ i, x ∈ some '' J.X i
    · obtain ⟨i,hi⟩ := h
      rw [deepDiskOrApexGrid_aux_folded J hi]
      obtain ⟨u,hu,rfl⟩ := hi
      exact deepDiskOrApexGrid_aux_transfer R (S := J.X i) (A := deepDiskOrApexGrid_aux_contract J) (Z := univ) (fun _ _ ↦ trivial) (fun _ a b ↦ ⟨i,a,b⟩)
        hu (J.conn i).1.choose_spec ((J.conn i).2 _ hu _ (J.conn i).1.choose_spec)
    rw [deepDiskOrApexGrid_aux_fold,dite_eq_right h]
    exact ⟨trivial,trivial,.refl⟩
  refine ⟨?_,fun _ ↦ deepDiskOrApexGrid_aux_fixed J,?_,?_⟩
  · rintro e ⟨i,h,_⟩ he
    exact deepDiskOrApexGrid_aux_offExt J h he.1
  · intro x
    by_cases h : ∃ i, x ∈ some '' J.X i
    · obtain ⟨i,hi⟩ := h
      rw [deepDiskOrApexGrid_aux_folded J hi]
      exact deepDiskOrApexGrid_aux_folded J (deepDiskOrApexGrid_aux_repIn J i)
    have eq : deepDiskOrApexGrid_aux_fold J x = x := by rw [deepDiskOrApexGrid_aux_fold,dite_eq_right h]
    exact congrArg (deepDiskOrApexGrid_aux_fold J) eq
  intro x y
  constructor
  · intro eq
    have w := move x
    rw [eq] at w
    exact deepDiskOrApexGrid_aux_then w (deepDiskOrApexGrid_aux_rev (move y))
  rintro ⟨_,_,w⟩
  induction w with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨_,_,e,⟨i,a,b⟩,he⟩ := step
    have eq := (deepDiskOrApexGrid_aux_folded J a).trans (deepDiskOrApexGrid_aux_folded J b).symm
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ih trivial).trans eq
    exact (ih trivial).trans eq.symm

private theorem deepDiskOrApexGrid_aux_active {e x y} (h : (deepDiskOrApexGrid_aux_full R).joins e x y)
    (inX : x ∉ deepDiskOrApexGrid_aux_ext B) (ne : deepDiskOrApexGrid_aux_fold J x ≠ deepDiskOrApexGrid_aux_fold J y) :
    e ∈ deepDiskOrApexGrid_aux_inside B \ deepDiskOrApexGrid_aux_contract J ∧ (deepDiskOrApexGrid_aux_after J).joins e (deepDiskOrApexGrid_aux_fold J x) (deepDiskOrApexGrid_aux_fold J y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨fun h ↦ inX h.1,deepDiskOrApexGrid_aux_unused J ne⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨fun h ↦ inX h.2,deepDiskOrApexGrid_aux_unused J ne.symm⟩,.inr ⟨rfl,rfl⟩⟩

private theorem deepDiskOrApexGrid_aux_spoke (i) : ∃ e ∈ deepDiskOrApexGrid_aux_inside B \ deepDiskOrApexGrid_aux_contract J,
    (deepDiskOrApexGrid_aux_after J).joins e none (deepDiskOrApexGrid_aux_rep J (i,0)) := by
  obtain ⟨e,he⟩ := J.contact i
  have mem : some (R.apexEnd e).val ∈ some '' J.X (i,0) := ⟨_,he,rfl⟩
  have h := deepDiskOrApexGrid_aux_folded J mem
  have diff : deepDiskOrApexGrid_aux_fold J (some (R.apexEnd e).val) ≠ deepDiskOrApexGrid_aux_fold J none := by
    rw [h,deepDiskOrApexGrid_aux_none]
    exact Option.some_ne_none _
  have step : (deepDiskOrApexGrid_aux_full R).joins (.inr e) (some (R.apexEnd e).val) none := .inr ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := deepDiskOrApexGrid_aux_active J step (deepDiskOrApexGrid_aux_offExt J mem) diff
  rw [h,deepDiskOrApexGrid_aux_none] at b
  exact ⟨_,a,b.symm⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R} {B : Deep.CaseB W}
  {m : ℕ} (J : deepDiskOrApexGrid_aux_branches B m)

private theorem deepDiskOrApexGrid_aux_simple (e : GridEdge m) : (grid m).tail e ≠ (grid m).head e := by
  cases e <;> simp [grid,Prod.ext_iff,Fin.ext_iff]

private theorem deepDiskOrApexGrid_aux_gridUnique (e f : GridEdge m)
    (h : ((grid m).tail e = (grid m).tail f ∧ (grid m).head e = (grid m).head f) ∨
      ((grid m).tail e = (grid m).head f ∧ (grid m).head e = (grid m).tail f)) : e = f := by
  cases e <;> cases f <;> simp [grid,Prod.ext_iff,Fin.ext_iff] at h ⊢ <;> omega

private theorem deepDiskOrApexGrid_aux_links :
    ∃ e : GridEdge m ↪ deepDiskOrApexGrid_aux_edgesAll R, ∀ i, e i ∈ deepDiskOrApexGrid_aux_inside B \ deepDiskOrApexGrid_aux_contract J ∧
      (deepDiskOrApexGrid_aux_after J).joins (e i) (deepDiskOrApexGrid_aux_rep J ((grid m).tail i)) (deepDiskOrApexGrid_aux_rep J ((grid m).head i)) := by
  have existsEdge (i : GridEdge m) : ∃ e ∈ deepDiskOrApexGrid_aux_inside B \ deepDiskOrApexGrid_aux_contract J,
      (deepDiskOrApexGrid_aux_after J).joins e (deepDiskOrApexGrid_aux_rep J ((grid m).tail i)) (deepDiskOrApexGrid_aux_rep J ((grid m).head i)) := by
    obtain ⟨x,hx,y,hy,adj⟩ := J.spans i
    obtain ⟨e,he⟩ := deepDiskOrApexGrid_aux_pairAll R adj
    have a : some x ∈ some '' J.X ((grid m).tail i) := ⟨x,hx,rfl⟩
    have b : some y ∈ some '' J.X ((grid m).head i) := ⟨y,hy,rfl⟩
    have ne : deepDiskOrApexGrid_aux_fold J (some x) ≠ deepDiskOrApexGrid_aux_fold J (some y) := by
      rw [deepDiskOrApexGrid_aux_folded J a,deepDiskOrApexGrid_aux_folded J b]
      exact (deepDiskOrApexGrid_aux_points J).injective.ne (deepDiskOrApexGrid_aux_simple i)
    rw [← deepDiskOrApexGrid_aux_folded J a,← deepDiskOrApexGrid_aux_folded J b]
    exact ⟨_,deepDiskOrApexGrid_aux_active J he (deepDiskOrApexGrid_aux_offExt J a) ne⟩
  choose e h using existsEdge
  refine ⟨⟨e,?_⟩,h⟩
  intro i j eq
  have hi := (h i).2
  rw [eq] at hi
  have inj : Injective (deepDiskOrApexGrid_aux_rep J) := (deepDiskOrApexGrid_aux_points J).injective
  apply deepDiskOrApexGrid_aux_gridUnique
  rcases hi with ⟨a,b⟩|⟨a,b⟩ <;> rcases (h j).2 with ⟨c,d⟩|⟨c,d⟩
  · exact .inl ⟨inj (a.symm.trans c),inj (b.symm.trans d)⟩
  · exact .inr ⟨inj (a.symm.trans c),inj (b.symm.trans d)⟩
  · exact .inr ⟨inj (b.symm.trans d),inj (a.symm.trans c)⟩
  exact .inl ⟨inj (b.symm.trans d),inj (a.symm.trans c)⟩

private def deepDiskOrApexGrid_aux_highEdges := {a | a ∈ deepDiskOrApexGrid_aux_inside B \ deepDiskOrApexGrid_aux_contract J ∨
  (a ∉ deepDiskOrApexGrid_aux_inside B ∧ 2*B.n ≤ deepDiskOrApexGrid_aux_lift B ((deepDiskOrApexGrid_aux_full R).tail a) ∧
    2*B.n ≤ deepDiskOrApexGrid_aux_lift B ((deepDiskOrApexGrid_aux_full R).head a))}

private def deepDiskOrApexGrid_aux_lane (i : Fin (m+1)) := deepDiskOrApexGrid_aux_fold J '' (some '' J.lane i)

private theorem deepDiskOrApexGrid_aux_highStep {x y} (a : 2*B.n ≤ deepDiskOrApexGrid_aux_level B x) (b : 2*B.n ≤ deepDiskOrApexGrid_aux_level B y)
    (adj : R.K.Adj x y) (ne : deepDiskOrApexGrid_aux_fold J (some x) ≠ deepDiskOrApexGrid_aux_fold J (some y)) :
    ∃ e ∈ deepDiskOrApexGrid_aux_highEdges J, (deepDiskOrApexGrid_aux_after J).joins e (deepDiskOrApexGrid_aux_fold J (some x)) (deepDiskOrApexGrid_aux_fold J (some y)) := by
  obtain ⟨e,he⟩ := deepDiskOrApexGrid_aux_pairAll R adj
  have h : (deepDiskOrApexGrid_aux_after J).joins (.inl e) (deepDiskOrApexGrid_aux_fold J (some x)) (deepDiskOrApexGrid_aux_fold J (some y)) :=
    he.imp (fun g ↦ ⟨congrArg (deepDiskOrApexGrid_aux_fold J) g.1,congrArg (deepDiskOrApexGrid_aux_fold J) g.2⟩)
      (fun g ↦ ⟨congrArg (deepDiskOrApexGrid_aux_fold J) g.1,congrArg (deepDiskOrApexGrid_aux_fold J) g.2⟩)
  refine ⟨_,?_,h⟩
  by_cases hi : Sum.inl e ∈ deepDiskOrApexGrid_aux_inside B
  · refine .inl ⟨hi,deepDiskOrApexGrid_aux_unused J ?_⟩
    rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
    · exact ne
    exact ne.symm
  refine .inr ⟨hi,?_⟩
  rcases he with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  · exact ⟨a,b⟩
  exact ⟨b,a⟩

private theorem deepDiskOrApexGrid_aux_lastHit (all : R.K.vertexSet = univ) (i : Fin (m+1)) {x y}
    (hx : x ∈ J.lane i) (atX : deepDiskOrApexGrid_aux_level B x = 2*B.n) (walk : deepDiskOrApexGrid_aux_route R.K (J.lane i) x y)
    (hi : 2*B.n ≤ deepDiskOrApexGrid_aux_level B y) :
    ∃ z ∈ J.lane i, deepDiskOrApexGrid_aux_level B z = 2*B.n ∧
      (deepDiskOrApexGrid_aux_after J).reaches (deepDiskOrApexGrid_aux_lane J i) (deepDiskOrApexGrid_aux_highEdges J)
        (deepDiskOrApexGrid_aux_fold J (some z)) (deepDiskOrApexGrid_aux_fold J (some y)) := by
  have mem (u) (hu : u ∈ J.lane i) : deepDiskOrApexGrid_aux_fold J (some u) ∈ deepDiskOrApexGrid_aux_lane J i :=
    mem_image_of_mem _ (mem_image_of_mem _ hu)
  induction walk with
  | refl => exact ⟨x,hx,atX,mem _ hx,mem _ hx,.refl⟩
  | @tail u v _ step ih =>
    obtain ⟨e,he,hu,hv⟩ := step
    by_cases eq : deepDiskOrApexGrid_aux_level B v = 2*B.n
    · exact ⟨v,hv,eq,mem _ hv,mem _ hv,.refl⟩
    have adj : R.K.Adj u v := ⟨e,he⟩
    have bound := deepDiskOrApexGrid_aux_lipschitz B all adj
    have high : 2*B.n ≤ deepDiskOrApexGrid_aux_level B u := by omega
    obtain ⟨z,hz,h,w⟩ := ih high
    refine ⟨z,hz,h,?_⟩
    by_cases same : deepDiskOrApexGrid_aux_fold J (some u) = deepDiskOrApexGrid_aux_fold J (some v)
    · rwa [← same]
    exact ⟨w.1,mem _ hv,w.2.2.tail ⟨mem _ hu,mem _ hv,deepDiskOrApexGrid_aux_highStep J high hi adj same⟩⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R} {B : Deep.CaseB W}
  {m : ℕ} (J : deepDiskOrApexGrid_aux_branches B m)

private theorem deepDiskOrApexGrid_aux_laneSpec {i x} (hx : x ∈ deepDiskOrApexGrid_aux_lane J i) :
    x = deepDiskOrApexGrid_aux_rep J (i,0) ∨ x ∈ some '' J.lane i ∧ x ∉ range (deepDiskOrApexGrid_aux_points J) := by
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
  by_cases h : ∃ p, some y ∈ some '' J.X p
  · obtain ⟨p,hp⟩ := h
    have same := deepDiskOrApexGrid_aux_folded J hp
    obtain ⟨z,hz,e⟩ := hp
    cases e
    rw [J.only i p y hy hz] at same
    exact .inl same
  rw [deepDiskOrApexGrid_aux_fold,dite_eq_right h]
  refine .inr ⟨⟨y,hy,rfl⟩,?_⟩
  rintro ⟨p,hp⟩
  exact h ⟨p,hp ▸ (show deepDiskOrApexGrid_aux_points J p ∈ some '' J.X p from deepDiskOrApexGrid_aux_repIn J p)⟩

private theorem deepDiskOrApexGrid_aux_laneSep : Pairwise fun i j ↦ Disjoint (deepDiskOrApexGrid_aux_lane J i) (deepDiskOrApexGrid_aux_lane J j) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x a b
  rcases deepDiskOrApexGrid_aux_laneSpec J a with rfl|⟨⟨u,hu,rfl⟩,no⟩
  · rcases deepDiskOrApexGrid_aux_laneSpec J b with h|h
    · exact ne (congrArg Prod.fst ((deepDiskOrApexGrid_aux_points J).injective h))
    exact h.2 (mem_range_self (f := deepDiskOrApexGrid_aux_points J) (i,0))
  rcases deepDiskOrApexGrid_aux_laneSpec J b with h|⟨⟨v,hv,e⟩,_⟩
  · exact no ⟨(j,0),h.symm⟩
  cases e
  exact disjoint_left.mp (J.sep ne) hu hv

private theorem deepDiskOrApexGrid_aux_lanes (all : R.K.vertexSet = univ) (i : Fin (m+1)) :
    ∃ P : Path (deepDiskOrApexGrid_aux_after J), range P.v ⊆ deepDiskOrApexGrid_aux_lane J i ∧
      P.v 0 ∈ deepDiskOrApexGrid_aux_ext B ∧ deepDiskOrApexGrid_aux_lift B (P.v 0) = 2*B.n ∧
      P.v (Fin.last _) = deepDiskOrApexGrid_aux_rep J (i,0) ∧ none ∉ range P.v ∧
      range P.v ∩ range (deepDiskOrApexGrid_aux_points J) = {deepDiskOrApexGrid_aux_rep J (i,0)} ∧ range P.e ⊆ deepDiskOrApexGrid_aux_highEdges J := by
  obtain ⟨x,hx,atX,y,hy,_,w⟩ := J.up i
  have high := (J.small _ hy).1
  obtain ⟨z,_,hz,p⟩ := deepDiskOrApexGrid_aux_lastHit J all i hx atX w (by omega)
  have out : some z ∈ deepDiskOrApexGrid_aux_ext B := deepDiskOrApexGrid_aux_outLower B (by have := B.positive; omega)
  have m : some y ∈ some '' J.X (i,0) := ⟨y,hy,rfl⟩
  rw [deepDiskOrApexGrid_aux_fixed J out,deepDiskOrApexGrid_aux_folded J m] at p
  obtain ⟨P,⟨a,b⟩,s,t⟩ := findingRuralCompassWithApex_aux_path p
  refine ⟨P,s,a.symm ▸ out,by rw [a]; exact hz,b,?_,?_,t⟩
  · intro h
    rcases deepDiskOrApexGrid_aux_laneSpec J (s h) with g|⟨⟨u,_,hu⟩,_⟩
    · exact Option.some_ne_none _ g.symm
    cases hu
  apply Subset.antisymm
  · rintro u ⟨h,k⟩
    exact (deepDiskOrApexGrid_aux_laneSpec J (s h)).resolve_right fun a ↦ a.2 k
  exact singleton_subset_iff.mpr ⟨⟨_,b⟩,⟨(i,0),rfl⟩⟩

private theorem deepDiskOrApexGrid_aux_apexMinor (all : R.K.vertexSet = univ) (eq : B.n = m+1)
    (J : deepDiskOrApexGrid_aux_branches B m) :
    apexMinor (deepDiskOrApexGrid_aux_full R) (deepDiskOrApexGrid_aux_inside B) (deepDiskOrApexGrid_aux_ext B) none (deepDiskOrApexGrid_aux_lift B) m := by
  obtain ⟨e,he⟩ := deepDiskOrApexGrid_aux_links J
  choose P hp using deepDiskOrApexGrid_aux_lanes J all
  obtain ⟨sub,h⟩ := deepDiskOrApexGrid_aux_contraction J
  refine ⟨_,sub,_,h,deepDiskOrApexGrid_aux_points J,e,P,?_,?_,he,deepDiskOrApexGrid_aux_spoke J,?_,?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨i,rfl⟩
    exact deepDiskOrApexGrid_aux_offExt J (deepDiskOrApexGrid_aux_repIn J i)
  · rintro x ⟨i,rfl⟩
    exact ⟨_,deepDiskOrApexGrid_aux_folded J (deepDiskOrApexGrid_aux_repIn J i)⟩
  · intro i j ne
    exact (deepDiskOrApexGrid_aux_laneSep J ne).mono (hp i).1 (hp j).1
  intro i
  obtain ⟨_,a,b,c,d,f,g⟩ := hp i
  refine ⟨a,b.trans (by rw [eq]),c,d,f,?_⟩
  intro x hx
  rcases g hx with h|⟨h,h1,h2⟩
  · exact .inl h
  exact .inr ⟨h,eq ▸ h1,eq ▸ h2⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I} {W : Deep.WorkingSquares R} (B : Deep.CaseB W)
  {X : Type} {m : ℕ}

private def deepDiskOrApexGrid_aux_keepEdges := {e : ↥R.K.edgeSet | Sum.inl e ∈ deepDiskOrApexGrid_aux_inside B}

private theorem deepDiskOrApexGrid_aux_minorIn (J : deepDiskOrApexGrid_aux_branches B m) :
    Deep.HasGridMinor (fun e : ↥(deepDiskOrApexGrid_aux_keepEdges B) ↦ (deepDiskOrApexGrid_aux_ordinary R).tail e.val)
      (fun e ↦ (deepDiskOrApexGrid_aux_ordinary R).head e.val) m := by
  have kept {i x y} (hx : x ∈ J.X i) {e} (h : R.K.IsLink e x y) :
      (⟨e,h.edge_mem⟩ : R.K.edgeSet) ∈ deepDiskOrApexGrid_aux_keepEdges B := by
    let f : R.K.edgeSet := ⟨e,h.edge_mem⟩
    have no : some x ∉ deepDiskOrApexGrid_aux_ext B := fun he ↦ (deepDiskOrApexGrid_aux_some _ _).mp he (J.small i hx)
    intro a
    change some ((deepDiskOrApexGrid_aux_ordinary R).tail f) ∈ deepDiskOrApexGrid_aux_ext B ∧ some ((deepDiskOrApexGrid_aux_ordinary R).head f) ∈ deepDiskOrApexGrid_aux_ext B at a
    rcases (deepDiskOrApexGrid_aux_linkAll R f).eq_and_eq_or_eq_and_eq h with ⟨b,_⟩|⟨_,b⟩
    · exact no (b ▸ a.1)
    exact no (b ▸ a.2)
  refine ⟨J.X,fun i j x a b ↦ by by_contra ne; exact disjoint_left.mp (J.dis ne) a b,
    fun i ↦ (J.conn i).1,?_,?_⟩
  · intro i c hc x hx y hy
    have walk := (J.conn i).2 x hx y hy
    clear hy
    induction walk with
    | refl => rfl
    | @tail u v _ step ih =>
      obtain ⟨e,h,hu,hv⟩ := step
      let f : deepDiskOrApexGrid_aux_keepEdges B := ⟨⟨e,h.edge_mem⟩,kept hu h⟩
      apply ih.trans
      rcases (deepDiskOrApexGrid_aux_linkAll R f.val).eq_and_eq_or_eq_and_eq h with ⟨a,b⟩|⟨a,b⟩
      · rw [← a,← b]
        exact hc f (by simpa only [a] using hu) (by simpa only [b] using hv)
      rw [← a,← b]
      exact (hc f (by simpa only [a] using hv) (by simpa only [b] using hu)).symm
  intro e
  obtain ⟨x,hx,y,hy,f,h⟩ := J.spans e
  let g : deepDiskOrApexGrid_aux_keepEdges B := ⟨⟨f,h.edge_mem⟩,kept hx h⟩
  refine ⟨g,?_⟩
  rcases (deepDiskOrApexGrid_aux_linkAll R g.val).eq_and_eq_or_eq_and_eq h with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨by simpa only [a] using hx,by simpa only [b] using hy⟩
  exact .inr ⟨by simpa only [a] using hy,by simpa only [b] using hx⟩

private def deepDiskOrApexGrid_aux_labels (q : deepDiskOrApexGrid_aux_coords R ≃ X) : deepDiskOrApexGrid_aux_edgesAll R ⊕ Fin R.extras ≃ X :=
  (Equiv.sumAssoc _ _ _).trans q

private def deepDiskOrApexGrid_aux_insideSet (q : deepDiskOrApexGrid_aux_coords R ≃ X) :=
  (fun e ↦ deepDiskOrApexGrid_aux_labels q (.inl e)) '' deepDiskOrApexGrid_aux_inside B

private theorem deepDiskOrApexGrid_aux_ambient (V : BinarySpace X) (q : deepDiskOrApexGrid_aux_coords R ≃ X)
    (eq : R.V = V.map (read (ZMod 2) q)) :
    extraReadings V (deepDiskOrApexGrid_aux_full R) (insert none {x ∈ deepDiskOrApexGrid_aux_ext B | deepDiskOrApexGrid_aux_lift B x = 0}) (deepDiskOrApexGrid_aux_labels q) := by
  have pos := B.positive
  have grad (a : Bits (Option U)) (z : Bits (Fin R.extras)) (e : deepDiskOrApexGrid_aux_edgesAll R) :
      deepDiskOrApexGrid_aux_letters R a z (Equiv.sumAssoc _ _ _ (.inl e)) =
        (deepDiskOrApexGrid_aux_full R).gradient (ZMod 2) a e := by
    cases e with
    | inl e =>
      change deepDiskOrApexGrid_aux_letters R a z (.inl e) = a (some ((deepDiskOrApexGrid_aux_ordinary R).head e)) -
        a (some ((deepDiskOrApexGrid_aux_ordinary R).tail e))
      rw [deepDiskOrApexGrid_aux_readEq a z e _ _ (deepDiskOrApexGrid_aux_linkAll R e)]
      simp only [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
    | inr i =>
      change a none - a (some (R.apexEnd i).val) = a (some (R.apexEnd i).val) - a none
      simp only [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  refine ⟨R.M,R.VF,?_,R.constants,?_⟩
  · intro a b h
    apply R.reads a b (h (mem_insert _ _))
    intro x hx
    have l := deepDiskOrApexGrid_aux_zeroLevel B hx
    exact h (.inr ⟨deepDiskOrApexGrid_aux_outLower B (by omega),l⟩)
  intro x
  rw [deepDiskOrApexGrid_aux_read V q eq]
  constructor
  · rintro ⟨a,z,hz,h⟩
    refine ⟨a,fun e ↦ (h _).trans (grad a z e),?_⟩
    convert hz using 1
    funext f
    change x (q (.inr (.inr f))) - R.M a f = z f
    rw [h]
    change R.M a f + z f - R.M a f = z f
    abel
  rintro ⟨a,h,hz⟩
  let z := fun f ↦ x (deepDiskOrApexGrid_aux_labels q (.inr f)) - R.M a f
  refine ⟨a,z,hz,?_⟩
  rintro (e|i|f)
  · exact (h (.inl e)).trans (grad a z (.inl e)).symm
  · exact (h (.inr i)).trans (grad a z (.inr i)).symm
  change x (deepDiskOrApexGrid_aux_labels q (.inr f)) = R.M a f + (x (deepDiskOrApexGrid_aux_labels q (.inr f)) - R.M a f)
  abel

private theorem deepDiskOrApexGrid_aux_widthIn [Fintype X] [Fintype U] (J : deepDiskOrApexGrid_aux_branches B m) (V : BinarySpace X)
    (q : deepDiskOrApexGrid_aux_coords R ≃ X) (eq : R.V = V.map (read (ZMod 2) q))
    {w} (large : deepDiskOrApexGrid_aux_size w ≤ m+1) : w < branchWidth (proj V (deepDiskOrApexGrid_aux_insideSet B q)) := by
  let f : deepDiskOrApexGrid_aux_keepEdges B ↪ X := ⟨fun e ↦ q (.inl e.val),
    fun _ _ h ↦ Subtype.ext (Sum.inl.inj (q.injective h))⟩
  refine deepDiskOrApexGrid_aux_width V f _ _ w m large (deepDiskOrApexGrid_aux_minorIn B J) ?_ ?_ _ (fun e ↦ ⟨.inl _,e.property,rfl⟩)
  · intro x hx
    obtain ⟨p,z,_,h⟩ := (deepDiskOrApexGrid_aux_read V q eq x).mp hx
    exact ⟨p ∘ some,fun e ↦ (h _).trans (deepDiskOrApexGrid_aux_readEq p z e.val _ _ (deepDiskOrApexGrid_aux_linkAll R e.val))⟩
  intro p
  let u : Bits (Option U) := fun s ↦ Option.elim s 0 p
  let x := deepDiskOrApexGrid_aux_letters R u 0 ∘ q.symm
  have val (e) : x (q e) = deepDiskOrApexGrid_aux_letters R u 0 e := congrArg _ (q.symm_apply_apply e)
  exact ⟨x,(deepDiskOrApexGrid_aux_read V q eq x).mpr ⟨u,0,R.VF.zero_mem,val⟩,fun e ↦
    (val _).trans (deepDiskOrApexGrid_aux_readEq u 0 e.val _ _ (deepDiskOrApexGrid_aux_linkAll R e.val))⟩

end

section

open Set

variable {R : Deep.RuralCompass U E I} {X : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype I]

private theorem deepDiskOrApexGrid_aux_caseB (W : Deep.WorkingSquares R) (V : BinarySpace X)
    (q : deepDiskOrApexGrid_aux_coords R ≃ X) (all : R.K.vertexSet = univ) (eq : R.V = V.map (read (ZMod 2) q))
    (w : ℕ) (B : Deep.CaseB W) (big : deepDiskOrApexGrid_aux_size w ≤ B.n) : deepDiskOrApexGrid_aux_result V w := by
  have pos := B.positive
  let m := B.n - 1
  have n : B.n = m+1 := by unfold m; omega
  let J := deepDiskOrApexGrid_aux_make B all n
  have size : deepDiskOrApexGrid_aux_size w ≤ (Deep.workingSide W.t).toNat + 1 := by
    have bound : (B.n : ℤ) * (B.τ+30 : ℤ) + 14 ≤ W.w.s := B.largest.1
    rw [(deepDiskOrApexGrid_aux_workSide W).2] at bound
    have le : (B.n : ℤ) ≤ (B.n : ℤ)*(B.τ+30 : ℤ) :=
      le_mul_of_one_le_right (by positivity) (by omega)
    omega
  have outer : w < branchWidth (proj V (deepDiskOrApexGrid_aux_insideSet B q)ᶜ) := by
    refine deepDiskOrApexGrid_aux_reserved W V q eq w size _ ?_
    rintro e he ⟨f,hf,h⟩
    have same : f = .inl e := Sum.inl.inj ((deepDiskOrApexGrid_aux_labels q).injective h)
    subst f
    obtain ⟨x,y,g⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet he
    have sub : W.reserved ≤ R.K := by
      refine le_trans (_root_.Graph.induce_le ?_) _root_.Graph.restrict_le
      intro u hu
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hu
      exact (W.M.subgraph _).1 hi
    have out (v) (hv : v ∈ W.reserved.vertexSet) : some v ∈ deepDiskOrApexGrid_aux_ext B :=
      deepDiskOrApexGrid_aux_outLower B ((deepDiskOrApexGrid_aux_keep B all hv).trans_lt (by omega))
    apply hf
    change some ((deepDiskOrApexGrid_aux_ordinary R).tail e) ∈ deepDiskOrApexGrid_aux_ext B ∧ some ((deepDiskOrApexGrid_aux_ordinary R).head e) ∈ deepDiskOrApexGrid_aux_ext B
    rcases (deepDiskOrApexGrid_aux_linkAll R e).eq_and_eq_or_eq_and_eq (sub.2 g) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact ⟨out _ g.left_mem,out _ g.right_mem⟩
    exact ⟨out _ g.right_mem,out _ g.left_mem⟩
  refine deepDiskOrApexGrid_aux_noDevices (n := B.n) ?_ big
    (deepDiskOrApexGrid_aux_widthIn B J V q eq (big.trans_eq n)) outer
  obtain ⟨cover,inter,inside⟩ := deepDiskOrApexGrid_aux_split B all
  exact ⟨m,Option U,deepDiskOrApexGrid_aux_edgesAll R,Fin R.extras,inferInstance,inferInstance,inferInstance,
    deepDiskOrApexGrid_aux_full R,deepDiskOrApexGrid_aux_inside B,deepDiskOrApexGrid_aux_left B,deepDiskOrApexGrid_aux_ext B,deepDiskOrApexGrid_aux_middle B,none,deepDiskOrApexGrid_aux_lift B,deepDiskOrApexGrid_aux_labels q,
    n,cover,inter,inside,compl_compl _ |>.subset,deepDiskOrApexGrid_aux_levels B all,
    deepDiskOrApexGrid_aux_apexMinor all n J,rfl,deepDiskOrApexGrid_aux_ambient B V q eq⟩

end

/-- Theorem 8.16 (Deep disk or apex grid). At height at least `80 * sStar + 260`, compression
gives `n ≥ nStar` and branch-width greater than w on each original device complement and
both compressed shores. As heights tend to infinity, compress every term on a tail so
that n and all these widths tend to infinity, uniformly over the devices. -/
theorem deepDiskOrApexGrid :
    (∀ w : ℕ,
      let nStar := 23 * (w + 1)
      let sStar := nStar * (5 * nStar + 38) + 14
      ∀ {X : Type} [Fintype X] (V : BinarySpace X) (h : ℕ),
        RuralCompass V h → 80 * sStar + 260 ≤ h →
        ∃ (Y : Type) (_ : Fintype Y) (D : Compression X Y) (W : BinarySpace Y)
          (inside : Set Y) (n : ℕ),
          nStar ≤ n ∧ (∀ j, w < branchWidth (proj V {e | D.tag e ≠ some j})) ∧
          D.Realizes V W ∧ (DeepDisk W inside n ∨ ApexGrid W inside n) ∧
          w < branchWidth (proj W inside) ∧ w < branchWidth (proj W insideᶜ)) ∧
    (∀ {X : ℕ → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i)) (h : ℕ → ℕ),
      (∀ i, RuralCompass (V i) (h i)) → Tendsto h atTop atTop →
      ∃ (N : ℕ) (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i))
        (D : ∀ i, Compression (X (N + i)) (Y i)) (W : ∀ i, BinarySpace (Y i))
        (inside : ∀ i, Set (Y i)) (n : ℕ → ℕ),
        Tendsto n atTop atTop ∧ wideComplements (fun i ↦ V (N + i)) D ∧
        (∀ i, (D i).Realizes (V (N + i)) (W i) ∧
          (DeepDisk (W i) (inside i) (n i) ∨ ApexGrid (W i) (inside i) (n i))) ∧
        Tendsto (fun i ↦ branchWidth (proj (W i) (inside i))) atTop atTop ∧
        Tendsto (fun i ↦ branchWidth (proj (W i) (inside i)ᶜ)) atTop atTop) := by
  have finite (w : ℕ) {X : Type} [Fintype X] (V : BinarySpace X) (h : ℕ)
      (hr : RuralCompass V h) (hh : deepDiskOrApexGrid_aux_threshold w ≤ h) : deepDiskOrApexGrid_aux_result V w := by
    obtain ⟨U,E,I,F,fu,fe,fi,ff,G,H,c,Z,v,l,comp,hc,rural,ex⟩ := hr
    obtain ⟨R,eq,_,q,_,hq⟩ := deepDiskOrApexGrid_aux_convert comp hc rural v l ex
    have height : R.H.h = h := by rw [eq]; rfl
    have large : 420 ≤ R.H.h := by rw [height]; unfold deepDiskOrApexGrid_aux_threshold at hh; dsimp only at hh; omega
    obtain ⟨A⟩ := deepDiskOrApexGrid_aux_squares R large
    rcases deepDiskOrApexGrid_aux_large w hh R height A with ⟨S,work,size,clean⟩|⟨B,big⟩
    · exact deepDiskOrApexGrid_aux_caseA A V q hq w S work size clean
    exact deepDiskOrApexGrid_aux_caseB A V q (by rw [eq]; rfl) hq w B big
  refine ⟨fun w ↦ @finite w,?_⟩
  · intro X _ V h hr hh
    have data (w : ℕ) : ∀ᶠ i in atTop, deepDiskOrApexGrid_aux_result (V i) w := by
      filter_upwards [hh.eventually (eventually_ge_atTop (deepDiskOrApexGrid_aux_threshold w))] with i hi
      exact finite w _ _ (hr i) hi
    obtain ⟨N,hN⟩ := eventually_atTop.1 (data 0)
    let r (i : ℕ) := Nat.findGreatest (deepDiskOrApexGrid_aux_result (V (N + i))) i
    have choice (i : ℕ) : deepDiskOrApexGrid_aux_result (V (N + i)) (r i) :=
      Nat.findGreatest_spec (Nat.zero_le i) (hN _ (Nat.le_add_right N i))
    have ht : Tendsto r atTop atTop := by
      refine tendsto_atTop.2 fun w ↦ ?_
      obtain ⟨M,hM⟩ := eventually_atTop.1 (data w)
      filter_upwards [eventually_ge_atTop w, eventually_ge_atTop M] with i hi h
      exact Nat.le_findGreatest hi (hM _ (h.trans (Nat.le_add_left i N)))
    unfold deepDiskOrApexGrid_aux_result at choice
    choose Y fin D W S n info using choice
    have depth (i) : r i ≤ n i := by
      have d := (info i).1
      unfold deepDiskOrApexGrid_aux_size at d
      omega
    exact ⟨N,Y,fin,D,W,S,n,tendsto_atTop_mono depth ht,
      fun w ↦ (ht.eventually (eventually_ge_atTop w)).mono fun i hi j ↦ hi.trans ((info i).2.1 j).le,
      fun i ↦ ⟨(info i).2.2.1,(info i).2.2.2.1⟩,
      tendsto_atTop_mono (fun i ↦ (info i).2.2.2.2.1.le) ht,
      tendsto_atTop_mono (fun i ↦ (info i).2.2.2.2.2.le) ht⟩

end GroupOptimization.DeltaModularIP.Disk
end

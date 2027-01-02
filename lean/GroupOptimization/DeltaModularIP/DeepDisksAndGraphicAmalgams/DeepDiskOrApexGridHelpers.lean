import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.CylindricalGridsHelpers
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.Rings.Strip

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

/-! ## Graphic amalgams across a disk -/

section

open Set Shared

variable {X : Type}

-- Put the graph and the extra readings on their original coordinate set.
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_scene [Fintype X] [Fintype E] [Fintype U] [Nonempty U]
    (V : BinarySpace X) (G : Graph U E) (B : Set U) (label : E ⊕ F ≃ X)
    (h : extraReadings V G B label) (Q : Set E)
    (rest : ∀ e ∉ Q, G.tail e ∈ B ∧ G.head e ∈ B) :
    let i : E → X := fun e ↦ label (.inl e)
    ∃ H : Scenery.Scene X U, Scenery.total H = V ∧ H.graph = i '' Q ∧ H.rim = B ∧
      ∀ e ∈ Q, H.a (i e) = G.tail e ∧ H.b (i e) = G.head e := by
  intro i
  let j : Q → X := i ∘ Subtype.val
  have inj : Injective j := (label.injective.comp Sum.inl_injective).comp Subtype.val_injective
  suffices Compass.Reads V j (G.tail ∘ Subtype.val) (G.head ∘ Subtype.val) B by
    obtain ⟨H,eq,a,b,g,r⟩ := Scenery.fromDisplay V j _ _ _ inj this
    have im : range j = i '' Q := by
      ext x
      exact ⟨by rintro ⟨e,rfl⟩; exact ⟨_,e.property,rfl⟩,by rintro ⟨e,he,rfl⟩; exact ⟨⟨e,he⟩,rfl⟩⟩
    exact ⟨H,eq,g.trans im,r,fun e he ↦ ⟨congrFun a ⟨e,he⟩,congrFun b ⟨e,he⟩⟩⟩
  apply (Compass.readings _ _ _ _ _).mp
  obtain ⟨M,V₀,loc,zero,mem⟩ := h
  have cut (a : Bits U) (e : E) :
      G.gradient (ZMod 2) a e = Clique.cuts G.tail G.head a e := by
    change a (G.head e) - a (G.tail e) = a (G.tail e) + a (G.head e)
    rw [sub_eq_add_neg,add_comm]
    have neg (x : ZMod 2) : -x = x := by revert x; decide
    rw [neg]
  let full (a : Bits U) := Sum.elim (G.gradient (ZMod 2) a) (M a) ∘ label.symm
  have gr (a : Bits U) : full a ∘ j = Clique.cuts (G.tail ∘ Subtype.val) (G.head ∘ Subtype.val) a := by
    funext e
    change full a (i e.val) = Clique.cuts G.tail G.head a e.val
    simp [full,i,cut]
  have valid (a) : full a ∈ V := by
    apply (mem _).mpr
    refine ⟨a,by intro e; simp [full],?_⟩
    simp [full]
    exact V₀.zero_mem
  constructor
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha,_⟩ := (mem x).mp hx
      exact ⟨a,funext fun e ↦ (cut a e.val).symm.trans (ha e.val).symm⟩
    rintro ⟨a,rfl⟩
    exact ⟨full a,valid a,gr a⟩
  intro a ha
  have eq : M a = 0 := (loc a (fun _ ↦ 0) (fun v hv ↦ ha v hv)).trans (zero 0)
  refine ⟨full a,valid a,gr a,?_⟩
  intro x hx
  obtain ⟨e|f,rfl⟩ := label.surjective x
  · have out : e ∉ Q := fun he ↦ hx ⟨⟨e,he⟩,rfl⟩
    simp [full,Graph.gradient,read,ha _ (rest e out).1,ha _ (rest e out).2]
  simp [full,eq]

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_tied (G : Graph U E) (A : Set E) (D : Set U)
    (conn : G.connected D A) (a b : X → U) (H : Set X)
    (lift : ∀ e ∈ A, G.tail e ∈ D → G.head e ∈ D →
      ∃ x ∈ H, a x = G.tail e ∧ b x = G.head e) :
    WallGraph.Tied a b H D := by
  intro w step u hu v hv
  have h := (conn.2 u hu v hv).2.2
  clear hv
  induction h with
  | refl => rfl
  | tail _ last ih =>
    obtain ⟨hx,hy,e,he,eq⟩ := last
    refine ih.trans (step _ hx _ hy ?_)
    rcases eq with ⟨l,r⟩|⟨l,r⟩
    · obtain ⟨x,m,s,t⟩ := lift e he (l.symm ▸ hx) (r.symm ▸ hy)
      exact ⟨x,m,.inl ⟨s.trans l,t.trans r⟩⟩
    obtain ⟨x,m,s,t⟩ := lift e he (l.symm ▸ hy) (r.symm ▸ hx)
    exact ⟨x,m,.inr ⟨s.trans l,t.trans r⟩⟩

-- A fibre of a contraction is connected in the edges being contracted.
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_fibre (G : Graph U E) (C : Set E) (f : U → U)
    (eq : ∀ x y, f x = f y ↔ G.reaches univ C x y) (z : U) (hz : f z = z) :
    G.connected {x | f x = z} C := by
  refine ⟨⟨z,hz⟩,?_⟩
  intro u hu v hv
  refine ⟨hu,hv,?_⟩
  have path := ((eq u v).mp ((show f u = z from hu).trans (Eq.symm hv))).2.2
  clear hv
  induction path with
  | refl => exact .refl
  | @tail x y p edge ih =>
    have hx : f x = z := ((eq u x).mpr ⟨trivial,trivial,p⟩).symm.trans hu
    have hy : f y = z := ((eq u y).mpr ⟨trivial,trivial,p.tail edge⟩).symm.trans hu
    exact ih.tail ⟨hx,hy,edge.2.2⟩

end

section

open Set Shared

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_map {X : Type} (G : Graph U E) (A : Set E) (D : Set U)
    (conn : WallGraph.Tied G.tail G.head A D) (a b : X → U) (H : Set X)
    (lift : ∀ e ∈ A, G.tail e ∈ D → G.head e ∈ D →
      ∃ x ∈ H, a x = G.tail e ∧ b x = G.head e) : WallGraph.Tied a b H D := by
  intro w step
  apply conn w
  rintro u hu v hv ⟨e,he,⟨l,r⟩|⟨l,r⟩⟩
  · obtain ⟨x,m,s,t⟩ := lift e he (l.symm ▸ hu) (r.symm ▸ hv)
    exact step _ hu _ hv ⟨x,m,.inl ⟨s.trans l,t.trans r⟩⟩
  obtain ⟨x,m,s,t⟩ := lift e he (l.symm ▸ hv) (r.symm ▸ hu)
  exact step _ hu _ hv ⟨x,m,.inr ⟨s.trans l,t.trans r⟩⟩

-- Lift the path until it first touches its terminal branch. The only
-- vertex used in that branch is the endpoint of the last edge.
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_walk (G : Graph U E) (C : Set E) (f : U → U)
    (idem : ∀ x, f (f x) = f x) (eq : ∀ x y, f x = f y ↔ G.reaches univ C x y)
    (P : Path (⟨f ∘ G.tail,f ∘ G.head⟩ : Graph U E))
    (start : f (P.v 0) = P.v 0) (diff : P.v 0 ≠ P.v (Fin.last _)) :
    ∃ (t : U) (D : Set U), f t = P.v (Fin.last _) ∧ P.v 0 ∈ D ∧ t ∈ D ∧
      (∀ x ∈ D, f x ∈ range P.v ∧ (f x = P.v (Fin.last _) → x = t)) ∧
      WallGraph.Tied G.tail G.head (C ∪ range P.e) D := by
  let endpt := P.v (Fin.last _)
  have pos : 0 < P.len := by
    by_contra! no
    apply diff
    exact congrArg P.v (Fin.ext (by simp; omega))
  let k : Fin P.len := ⟨P.len-1,by omega⟩
  have last : k.succ = Fin.last P.len := by ext; simp [k]; omega
  have lifts (j) : ∃ u v, f u = P.v (Fin.castSucc j) ∧ f v = P.v j.succ ∧ G.joins (P.e j) u v := by
    rcases P.step j with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨_,_,a,b,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,b,a,.inr ⟨rfl,rfl⟩⟩
  choose u v hu hv edge using lifts
  let t := v k
  have ft : f t = endpt := (hv k).trans (congrArg P.v last)
  let D := {x | f x ∈ range P.v ∧ (f x = endpt → x = t)}
  have init : P.v 0 ∈ D :=
    ⟨⟨0,start.symm⟩,fun h ↦ (diff (start.symm.trans h)).elim⟩
  refine ⟨t,D,ft,init,⟨⟨_,ft.symm⟩,fun _ ↦ rfl⟩,fun x hx ↦ hx,?_⟩
  intro w adj
  have same (x y) (hx : x ∈ D) (hy : y ∈ D) (e : f x = f y) : w x = w y := by
    by_cases final : f x = endpt
    · rw [hx.2 final,hy.2 (e.symm.trans final)]
    have sub : {z | f z = f x} ⊆ D := by
      intro z hz
      change f z = f x at hz
      exact ⟨hz.symm ▸ hx.1,fun h ↦ (final (hz.symm.trans h)).elim⟩
    have tied := graphicAmalgamAtDeepDiskOrApexGrid_aux_tied G C _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_fibre G C f eq _ (idem x)) G.tail G.head C
      (fun i hi _ _ ↦ ⟨i,hi,rfl,rfl⟩)
    apply tied w _ x rfl y e.symm
    rintro a ha b hb ⟨i,hi,j⟩
    exact adj _ (sub ha) _ (sub hb) ⟨i,.inl hi,j⟩
  have go (j : Fin (P.len+1)) (x) (hx : x ∈ D) (fx : f x = P.v j) : w x = w (P.v 0) := by
    induction j using Fin.induction generalizing x with
    | zero => exact same x _ hx init (fx.trans start.symm)
    | succ j ih =>
      have inU : u j ∈ D := by
        refine ⟨⟨_,(hu j).symm⟩,fun he ↦ ?_⟩
        have := P.v.injective ((hu j).symm.trans he)
        exact (Fin.castSucc_ne_last j this).elim
      have inV : v j ∈ D := by
        refine ⟨⟨_,(hv j).symm⟩,fun he ↦ ?_⟩
        have := P.v.injective ((hv j).symm.trans he)
        exact congrArg v (Fin.succ_injective _ (this.trans last.symm))
      exact (same _ _ hx inV (fx.trans (hv j).symm)).trans
        ((adj _ inU _ inV ⟨P.e j,.inr (mem_range_self _),edge j⟩).symm.trans
          (ih _ inU (hu j)))
  intro x hx y hy
  obtain ⟨i,hi⟩ := hx.1
  obtain ⟨j,hj⟩ := hy.1
  exact (go i x hx hi.symm).trans (go j y hy hj.symm).symm

end

section

open Set Shared

variable {X : Type} {m : ℕ}

private structure graphicAmalgamAtDeepDiskOrApexGrid_aux_apexData (G : Graph U E) (m : ℕ) where
  A : Set E
  L : Set U
  R : Set U
  B : Set U
  o : U
  l : U → ℕ
  C : Set E
  f : U → U
  v : GridPoint m ↪ U
  e : GridEdge m ↪ E
  P : Fin (m+1) → Path (⟨f ∘ G.tail,f ∘ G.head⟩ : Graph U E)
  shores : L ∩ R = insert o B
  left : A ⊆ G.induced L
  right : Aᶜ ⊆ G.induced R
  lev : levels G A R B o l (m+1)
  sub : C ⊆ A
  shrink : contracted G C R f
  off : Disjoint (range v) R
  rep : range v ⊆ range f
  edges : ∀ i, e i ∈ A \ C ∧ (⟨f ∘ G.tail,f ∘ G.head⟩ : Graph U E).joins (e i)
    (v ((grid m).tail i)) (v ((grid m).head i))
  spoke : ∀ i, ∃ a ∈ A \ C, (⟨f ∘ G.tail,f ∘ G.head⟩ : Graph U E).joins a o (v (i,0))
  apart : Pairwise (fun i j ↦ Disjoint (range (P i).v) (range (P j).v))
  paths : ∀ i, (P i).v 0 ∈ R ∧ l ((P i).v 0) = 2*(m+1) ∧
    (P i).v (Fin.last _) = v (i,0) ∧ o ∉ range (P i).v ∧
    range (P i).v ∩ range v = {v (i,0)} ∧
    ∀ a ∈ range (P i).e, a ∈ A \ C ∨
      (a ∉ A ∧ 2*(m+1) ≤ l (G.tail a) ∧ 2*(m+1) ≤ l (G.head a))

variable (D : graphicAmalgamAtDeepDiskOrApexGrid_aux_apexData G m)

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_root (j : Option (GridPoint m)) := j.elim D.o D.v

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_cells (j : Option (GridPoint m)) := {x | D.f x = graphicAmalgamAtDeepDiskOrApexGrid_aux_root D j}

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_outer : D.o ∈ D.R := by
  have h : D.o ∈ D.L ∩ D.R := D.shores.symm ▸ mem_insert _ _
  exact h.2

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_branches (H : Scenery.Scene X U) (i : E → X)
    (a : H.a ∘ i = G.tail) (b : H.b ∘ i = G.head) (graph : H.graph = range i) :
    WallGraph.Model H.a H.b H.graph Cylinder.src Cylinder.dst (graphicAmalgamAtDeepDiskOrApexGrid_aux_cells D) := by
  have ne (x) : D.v x ≠ D.o :=
    fun h ↦ disjoint_left.mp D.off (mem_range_self x) (h.symm ▸ graphicAmalgamAtDeepDiskOrApexGrid_aux_outer D)
  have rep (j) : D.f (graphicAmalgamAtDeepDiskOrApexGrid_aux_root D j) = graphicAmalgamAtDeepDiskOrApexGrid_aux_root D j := by
    cases j with
    | none => exact D.shrink.1 _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_outer D)
    | some x =>
      obtain ⟨y,eq⟩ := D.rep (mem_range_self x)
      change D.f (D.v x) = D.v x
      rw [← eq]
      exact D.shrink.2.1 y
  have inj : Injective (graphicAmalgamAtDeepDiskOrApexGrid_aux_root D) := by
    rintro (_|x) (_|y) e
    · rfl
    · exact (ne y e.symm).elim
    · exact (ne x e).elim
    exact congrArg some (D.v.injective e)
  refine ⟨fun j ↦ ⟨_,rep j⟩,fun _ _ _ hx hy ↦ inj (Eq.trans (Eq.symm hx) hy),?_,?_⟩
  · intro j
    exact graphicAmalgamAtDeepDiskOrApexGrid_aux_tied G D.C _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_fibre G D.C D.f D.shrink.2.2 _ (rep j)) H.a H.b H.graph
      (fun e _ _ _ ↦ ⟨i e,graph.symm ▸ mem_range_self _,congrFun a e,congrFun b e⟩)
  intro z
  have get : ∃ e, (⟨D.f ∘ G.tail,D.f ∘ G.head⟩ : Graph U E).joins e
      (graphicAmalgamAtDeepDiskOrApexGrid_aux_root D (Cylinder.src z)) (graphicAmalgamAtDeepDiskOrApexGrid_aux_root D (Cylinder.dst z)) := by
    cases z with
    | inl j =>
      obtain ⟨e,_,eq⟩ := D.spoke j
      exact ⟨e,eq⟩
    | inr e => exact ⟨D.e e,(D.edges e).2⟩
  obtain ⟨e,⟨x,y⟩|⟨x,y⟩⟩ := get
  · exact ⟨G.tail e,x,G.head e,y,i e,graph.symm ▸ mem_range_self _,.inl ⟨congrFun a e,congrFun b e⟩⟩
  exact ⟨G.head e,y,G.tail e,x,i e,graph.symm ▸ mem_range_self _,.inr ⟨congrFun a e,congrFun b e⟩⟩

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_height (x : U) : ℕ :=
  if x ∈ D.R ∧ x ≠ D.o then D.l x else 3*(m+1)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_high (x : U) (hx : x ∈ D.L) : graphicAmalgamAtDeepDiskOrApexGrid_aux_height D x = 3*(m+1) := by
  unfold graphicAmalgamAtDeepDiskOrApexGrid_aux_height
  split
  · rename_i hr
    have mem : x ∈ insert D.o D.B := D.shores ▸ (show x ∈ D.L ∩ D.R from ⟨hx,hr.1⟩)
    exact ((D.lev.2.2.1 x ⟨hr.1,hr.2⟩).2.mp ((mem_insert_iff.mp mem).resolve_left hr.2))
  rfl

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed (t : Fin (m+1) → U) (x : U) :=
  D.f x ≠ D.o ∧ (D.f x ∈ range D.v → x ∈ range t)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary (t : Fin (m+1) → U) (x : U) (h : x ∈ D.R) (ne : x ≠ D.o) :
    graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t x ∧ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D x = D.l x := by
  unfold graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed
  rw [D.shrink.1 x h]
  exact ⟨⟨ne,fun i ↦ (disjoint_left.mp D.off i h).elim⟩,ite_eq_left ⟨h,ne⟩⟩

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_grade (e : E) (a : G.tail e ≠ D.o) (b : G.head e ≠ D.o) :
    Terrace.Step (graphicAmalgamAtDeepDiskOrApexGrid_aux_height D) (G.tail e) (G.head e) := by
  unfold Terrace.Step
  by_cases inside : e ∈ D.A
  · rw [graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (D.left inside).1,graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (D.left inside).2]
    omega
  have h := D.lev.2.2.2.2 e inside a b
  unfold Nat.dist at h
  unfold graphicAmalgamAtDeepDiskOrApexGrid_aux_height
  rw [ite_eq_left ⟨(D.right inside).1,a⟩,ite_eq_left ⟨(D.right inside).2,b⟩]
  omega

end

section

open Set Shared

variable {X : Type} {m : ℕ} (D : graphicAmalgamAtDeepDiskOrApexGrid_aux_apexData G m)

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_band (H : Scenery.Scene X U) (t : Fin (m+1) → U) :=
  {e ∈ H.graph | graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t (H.a e) ∧ graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t (H.b e)}

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_nonapex (t : Fin (m+1) → U) (x) (hx : graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t x) : x ≠ D.o := by
  rintro rfl
  exact hx.1 (D.shrink.1 _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_outer D))

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_paths (H : Scenery.Scene X U) (i : E → X)
    (a : H.a ∘ i = G.tail) (b : H.b ∘ i = G.head) (graph : H.graph = range i) :
    ∃ t : Fin (m+1) → U, (∀ j, D.f (t j) = D.v (j,0)) ∧
      Terrace.Traffic H.a H.b
        (Terrace.induced H.a H.b (graphicAmalgamAtDeepDiskOrApexGrid_aux_band D H t) {x | 2*(m+1) ≤ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D x})
        {x | x ≠ D.o} (graphicAmalgamAtDeepDiskOrApexGrid_aux_height D) (range t) (m+1) := by
  have start (j) := (D.paths j).1
  have diff (j) : (D.P j).v 0 ≠ (D.P j).v (Fin.last _) := by
    rw [(D.paths j).2.2.1]
    intro e
    exact disjoint_left.mp D.off (mem_range_self (j,0)) (e ▸ start j)
  choose t T ft init tip along conn using fun j ↦ graphicAmalgamAtDeepDiskOrApexGrid_aux_walk G D.C D.f D.shrink.2.1
    D.shrink.2.2 (D.P j) (D.shrink.1 _ (start j)) (diff j)
  have dest (j) := (ft j).trans (D.paths j).2.2.1
  have ok (j) (x) (hx : x ∈ T j) : graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t x := by
    obtain ⟨mem,endpt⟩ := along j x hx
    refine ⟨fun eq ↦ (D.paths j).2.2.2.1 (eq ▸ mem),fun grid ↦ ?_⟩
    have atEnd : D.f x ∈ range (D.P j).v ∩ range D.v := ⟨mem,grid⟩
    rw [(D.paths j).2.2.2.2.1,mem_singleton_iff] at atEnd
    exact ⟨j,(endpt (atEnd.trans (D.paths j).2.2.1.symm)).symm⟩
  have separate : Pairwise (fun j k ↦ Disjoint (T j) (T k)) := by
    intro j k ne
    exact disjoint_left.mpr (fun x hx hy ↦ disjoint_left.mp (D.apart ne)
      (along j x hx).1 (along k x hy).1)
  have inj : Injective T := by
    intro j k eq
    by_contra ne
    exact disjoint_left.mp (separate ne) (tip j) (eq ▸ tip j)
  let K := Terrace.induced H.a H.b (graphicAmalgamAtDeepDiskOrApexGrid_aux_band D H t) {x | 2*(m+1) ≤ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D x}
  refine ⟨t,dest,range T,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ ne
    exact separate (fun h ↦ ne (congrArg T h))
  · rintro _ ⟨j,rfl⟩
    have ordinary := graphicAmalgamAtDeepDiskOrApexGrid_aux_nonapex D t _ (ok j _ (init j))
    have height := (graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ (start j) ordinary).2.trans (D.paths j).2.1
    refine ⟨?_,⟨_,⟨ordinary,height⟩,init j⟩,⟨_,mem_range_self j,tip j⟩⟩
    apply graphicAmalgamAtDeepDiskOrApexGrid_aux_map G _ _ (conn j)
    intro e he x y
    have oa := ok j _ x
    have ob := ok j _ y
    have high : 2*(m+1) ≤ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D (G.tail e) ∧ 2*(m+1) ≤ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D (G.head e) := by
      by_cases ha : e ∈ D.A
      · rw [graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (D.left ha).1,graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (D.left ha).2]
        omega
      have path : e ∈ range (D.P j).e := he.resolve_left (fun hc ↦ ha (D.sub hc))
      have above := ((D.paths j).2.2.2.2.2 e path).resolve_left (fun h ↦ ha h.1)
      rw [(graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ (D.right ha).1 (graphicAmalgamAtDeepDiskOrApexGrid_aux_nonapex D t _ oa)).2,
        (graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ (D.right ha).2 (graphicAmalgamAtDeepDiskOrApexGrid_aux_nonapex D t _ ob)).2]
      exact above.2
    have aa : H.a (i e) = G.tail e := congrFun a e
    have bb : H.b (i e) = G.head e := congrFun b e
    have hk : i e ∈ K := by
      change (i e ∈ H.graph ∧ graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t (H.a (i e)) ∧ graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t (H.b (i e))) ∧
        2*(m+1) ≤ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D (H.a (i e)) ∧ 2*(m+1) ≤ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D (H.b (i e))
      rw [aa,bb,graph]
      exact ⟨⟨mem_range_self _,oa,ob⟩,high⟩
    exact ⟨⟨i e,hk⟩,mem_univ _,aa,bb⟩
  rw [ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_rows (H : Scenery.Scene X U) (i : E → X)
    (a : H.a ∘ i = G.tail) (b : H.b ∘ i = G.head) (graph : H.graph = range i)
    (t : Fin (m+1) → U) :
    Terrace.Rows H.a H.b (graphicAmalgamAtDeepDiskOrApexGrid_aux_band D H t) {x | x ≠ D.o} (graphicAmalgamAtDeepDiskOrApexGrid_aux_height D) (3*(m+1)) := by
  intro j lo hi
  have eq : Terrace.slice {x | x ≠ D.o} (graphicAmalgamAtDeepDiskOrApexGrid_aux_height D) j =
      {x ∈ D.R \ {D.o} | D.l x = j} := by
    ext x
    change (x ≠ D.o ∧ graphicAmalgamAtDeepDiskOrApexGrid_aux_height D x = j) ↔ (x ∈ D.R ∧ x ≠ D.o) ∧ D.l x = j
    unfold graphicAmalgamAtDeepDiskOrApexGrid_aux_height
    split <;> grind
  rw [eq]
  have conn := D.lev.2.2.2.1 j lo hi
  refine ⟨conn.1,graphicAmalgamAtDeepDiskOrApexGrid_aux_tied G _ _ conn _ _ _ ?_⟩
  intro e _ x y
  have aa : H.a (i e) = G.tail e := congrFun a e
  have bb : H.b (i e) = G.head e := congrFun b e
  refine ⟨i e,⟨graph.symm ▸ mem_range_self _,?_,?_⟩,aa,bb⟩
  · rw [aa]
    exact (graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ x.1.1 x.1.2).1
  rw [bb]
  exact (graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ y.1.1 y.1.2).1

end

section

open Set Shared

variable {X : Type} {m : ℕ} (D : graphicAmalgamAtDeepDiskOrApexGrid_aux_apexData G m)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_place [Fintype U] (H : Scenery.Scene X U) (i : E → X)
    (a : H.a ∘ i = G.tail) (b : H.b ∘ i = G.head) (graph : H.graph = range i)
    (rim : H.rim = insert D.o {x ∈ D.R | D.l x = 0}) :
    Terrace.Placed (Scenery.total H) (i '' D.A) m := by
  let B := insert D.o D.B
  have onB (x) (hx : x ∈ B) : x ∈ D.L ∩ D.R := D.shores.symm ▸ hx
  have shift (x) (hx : x ∈ D.L) (hr : x ∈ D.R) : x ∈ B := by
    change x ∈ insert D.o D.B
    rw [← D.shores]
    exact ⟨hx,hr⟩
  have pos : 0 < Fintype.card B :=
    Fintype.card_pos_iff.mpr ⟨⟨D.o,mem_insert _ _⟩⟩
  let d := Fintype.card B - 1
  let e : Fin (d+1) ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold d; omega)
  let p := fun j ↦ (e j).val
  have out (x) (hx : x ∈ D.R) : x ∈ (D.R \ B) ∪ range p := by
    by_cases h : x ∈ B
    · obtain ⟨j,hj⟩ := e.surjective ⟨x,h⟩
      exact .inr ⟨j,congrArg Subtype.val hj⟩
    exact .inl ⟨hx,h⟩
  have div : Scenery.Divide H (i '' D.A) p (D.R \ B) := by
    refine ⟨by rw [graph]; exact image_subset_range _ _,Subtype.val_injective.comp e.injective,
      fun j hj ↦ hj.2 (e j).property,?_,?_,?_⟩
    · rw [rim]
      rintro x (rfl|hx)
      · exact out _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_outer D)
      exact out _ hx.1
    · rintro _ ⟨z,hz,rfl⟩
      rw [show H.a (i z) = _ from congrFun a z,show H.b (i z) = _ from congrFun b z]
      exact ⟨fun h ↦ h.2 (shift _ (D.left hz).1 h.1),fun h ↦ h.2 (shift _ (D.left hz).2 h.1)⟩
    rw [graph]
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    have he := D.right (show z ∈ D.Aᶜ from fun h ↦ hz (mem_image_of_mem i h))
    rw [show H.a (i z) = _ from congrFun a z,show H.b (i z) = _ from congrFun b z]
    exact ⟨out _ he.1,out _ he.2⟩
  obtain ⟨t,tops,paths⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_paths D H i a b graph
  refine ⟨U,inferInstance,d,H,p,D.R \ B,graphicAmalgamAtDeepDiskOrApexGrid_aux_band D H t,{x | x ≠ D.o},graphicAmalgamAtDeepDiskOrApexGrid_aux_height D,D.o,t,
    graphicAmalgamAtDeepDiskOrApexGrid_aux_cells D,rfl,div,?_⟩
  have live (x) (hx : graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t x) := graphicAmalgamAtDeepDiskOrApexGrid_aux_nonapex D t x hx
  have touch (x) (hx : graphicAmalgamAtDeepDiskOrApexGrid_aux_allowed D t x) (cells : x ∈ ⋃ j, graphicAmalgamAtDeepDiskOrApexGrid_aux_cells D j) : x ∈ range t := by
    obtain ⟨_|j,hj⟩ := mem_iUnion.mp cells
    · exact (hx.1 hj).elim
    exact hx.2 ⟨j,Eq.symm hj⟩
  refine ⟨fun _ h ↦ h.1,fun h ↦ h rfl,⟨fun _ h ↦ ⟨live _ h.2.1,live _ h.2.2⟩,?_⟩,
    graphicAmalgamAtDeepDiskOrApexGrid_aux_rows D H i a b graph t,⟨?_,?_,?_⟩,?_,graphicAmalgamAtDeepDiskOrApexGrid_aux_branches D H i a b graph,
    D.shrink.1 _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_outer D),tops,?_,?_,paths⟩
  · intro z hz
    obtain ⟨y,rfl⟩ := (show z ∈ range i from graph ▸ hz.1)
    have ha := live _ hz.2.1
    have hb := live _ hz.2.2
    rw [show H.a (i y) = _ from congrFun a y] at ha ⊢
    rw [show H.b (i y) = _ from congrFun b y] at hb ⊢
    exact graphicAmalgamAtDeepDiskOrApexGrid_aux_grade D y ha hb
  · rw [rim]
    rintro x (rfl|hx)
    · exact mem_insert _ _
    by_cases eq : x = D.o
    · exact mem_insert_iff.mpr (.inl eq)
    exact mem_insert_iff.mpr (.inr ⟨eq,(graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t x hx.1 eq).2.trans hx.2⟩)
  · intro j
    exact (graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (onB (p j) (e j).property).1).ge
  · rw [graph]
    rintro _ ⟨⟨⟨y,rfl⟩,hy⟩,_⟩
    have he := D.right (show y ∈ D.Aᶜ from fun h ↦ hy (mem_image_of_mem i h))
    by_cases u : H.a (i y) = D.o
    · exact .inr (.inl u)
    by_cases v : H.b (i y) = D.o
    · exact .inr (.inr v)
    left
    refine ⟨graph.symm ▸ mem_range_self _,(graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ ?_ u).1,
      (graphicAmalgamAtDeepDiskOrApexGrid_aux_ordinary D t _ ?_ v).1⟩
    · rw [show H.a (i y) = _ from congrFun a y]
      exact he.1
    rw [show H.b (i y) = _ from congrFun b y]
    exact he.2
  · rintro _ ⟨y,hy,rfl⟩
    rw [show H.a (i y) = _ from congrFun a y,show H.b (i y) = _ from congrFun b y]
    exact ⟨(graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (D.left hy).1).ge,(graphicAmalgamAtDeepDiskOrApexGrid_aux_high D _ (D.left hy).2).ge⟩
  · intro j x hx
    change D.f x = graphicAmalgamAtDeepDiskOrApexGrid_aux_root D j at hx
    unfold graphicAmalgamAtDeepDiskOrApexGrid_aux_height
    split
    · rename_i hr
      rw [D.shrink.1 _ hr.1] at hx
      cases j with
      | none => exact (hr.2 hx).elim
      | some y => exact (disjoint_left.mp D.off ⟨y,hx.symm⟩ hr.1).elim
    exact le_rfl
  rintro _ ⟨⟨z,hz,rfl⟩|⟨z,hz,rfl⟩,cells⟩
  · exact touch _ hz.2.1 cells
  exact touch _ hz.2.2 cells

theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_apex {V : BinarySpace X} [Fintype X] {inside : Set X}
    (h : ApexGrid V inside n) : ∃ m, n = m+1 ∧ Terrace.Placed V inside m := by
  obtain ⟨m,U,E,F,fu,fe,_,G,A,L,R,B,o,l,label,rfl,_,shores,left,right,lev,
    ⟨C,sub,f,shrink,v,e,P,off,rep,edges,spoke,apart,paths⟩,rfl,readings⟩ := h
  let D : graphicAmalgamAtDeepDiskOrApexGrid_aux_apexData G m :=
    ⟨A,L,R,B,o,l,C,f,v,e,P,shores,left,right,lev,sub,shrink,off,rep,edges,spoke,apart,paths⟩
  let _ : Nonempty U := ⟨o⟩
  obtain ⟨H,eq,graph,rim,ends⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_scene V G _ label readings univ (by simp)
  rw [image_univ] at graph
  exact ⟨m,rfl,eq ▸ graphicAmalgamAtDeepDiskOrApexGrid_aux_place D H _ (funext fun e ↦ (ends e trivial).1)
    (funext fun e ↦ (ends e trivial).2) graph rim⟩

end

/-! ### Polygonal paths, cycle sides and face incidences -/

section

open PlaneWall Real

-- Angles describing the same final radius can differ by a full turn.
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_rotation {V E : Type} [Fintype V] [Fintype E]
    {G : PlaneWall.Graph V E} {v : V → ℂ} {P : E → PolygonalPath}
    (h : PlaneWall.Drawing G v P) {faces : E → Set (Set Sphere)}
    (vertex : VertexSectors G v P faces) (x : V) (w : Set Sphere → ZMod 2)
    (same : ∀ e b, G e b = x → ∀ l ∈ faces e, ∀ r ∈ faces e, w l = w r) :
    ∃ z, ∀ e b, G e b = x → ∀ l ∈ faces e, w l = z := by
  let q (i : E × Bool) := G i.1 i.2
  let u (i : E × Bool) := endRay (P i.1) i.2
  let D (z : V) := directions (drawingParts P) (v z)
  have bij (i : E × Bool) : Set.BijOn u {j | q j = q i} (D (q i)) :=
    (vertex (q i) ⟨i.1,i.2,rfl⟩).1
  have small (z : V) : ∃ r : ℝ, 0 < r ∧ Radial (drawingParts P) (v z) r ∧
      ∀ w, z ≠ w → r < Dist.dist (v z) (v w) := by
    obtain ⟨u,hu,good⟩ := planeLocalStructure.1 _ (v z) (DrawingFacts.parts h)
      (DrawingFacts.segments h)
    have miss : v z ∈ (Set.range v \ {v z})ᶜ := fun hz ↦ hz.2 rfl
    obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp
      ((Set.finite_range v).sdiff (t := {v z})).isClosed.isOpen_compl (v z) miss
    have pos := lt_min hu (half_pos hs)
    refine ⟨_,pos,(good _ ⟨pos,min_le_left ..⟩).1,fun w ne ↦ ?_⟩
    by_contra! le
    have lt : Dist.dist (v w) (v z) < s := by
      rw [dist_comm]
      exact le.trans_lt ((min_le_right ..).trans_lt (half_lt_self hs))
    exact sub (Metric.mem_ball.mpr lt) ⟨Set.mem_range_self w,fun e ↦ ne (h.1.1 e).symm⟩
  choose r pos rad far using small
  let S (i : E × Bool) (a b) := sector (v (q i)) (r (q i)) a b
  have pick (i : E × Bool) : ∃ a t b O U,
      t = Complex.arg (u i) ∧ ray t = u i ∧ Consecutive (D (q i)) a t ∧ Consecutive (D (q i)) t b ∧
      Face v P O ∧ Face v P U ∧ faces i.1 = {O,U} ∧
      liftPlane (S i a t) ⊆ O ∧ liftPlane (S i t b) ⊆ U := by
    have fin : (D (q i)).Finite := (Set.toFinite _).image u |>.subset (bij i).surjOn
    have mem := (bij i).mapsTo (show i ∈ {j | q j = q i} from rfl)
    have unit : ‖u i‖ = 1 := by
      obtain ⟨⟨s,z⟩,⟨_,_,_,ne⟩,eq⟩ := mem
      rw [← eq]
      change ‖direction (v (q i)) z‖ = 1
      change z ≠ v (q i) at ne
      simp [direction, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]
    let t := Complex.arg (u i)
    have ht : ray t = u i := by
      simpa [unit,ray,t] using Complex.norm_mul_exp_arg_mul_I (u i)
    obtain ⟨a,b,ha,hb⟩ := DrawingFacts.angles fin (ht.symm ▸ mem : ray t ∈ D (q i))
    have loc := (vertex (q i) ⟨i.1,i.2,rfl⟩).2 _ (pos (q i))
      (rad (q i)) (fun w iso ↦ far (q i) w (iso i.1 i.2))
    obtain ⟨O,U,ho,hu,eq,so,su,_⟩ := loc.2 i.1 i.2 rfl a t b ha hb ht
    exact ⟨a,t,b,O,U,rfl,ht,ha,hb,ho,hu,eq,so,su⟩
  choose a t b L R angles ht ha hb hl hr eq left right using pick
  have next (i : E × Bool) : ∃ j, q j = q i ∧ u j = ray (b i) :=
    (bij i).surjOn (hb i).2.2.2.1
  choose next hq hu using next
  have gap (i) : ray (t i) = ray (a (next i)) ∧
      ∀ p r, sector p r (t i) (b i) ⊆ sector p r (a (next i)) (t (next i)) :=
    DrawingFacts.gap (hb i) (by rw [← hq i]; exact ha (next i))
      ((ht (next i)).trans (hu i)).symm
  have linked (i) : L (next i) = R i := by
    obtain ⟨z,hz⟩ := DrawingFacts.sector (p := v (q i)) (hb i).1 (pos (q i))
    have hz' : z ∈ S (next i) (a (next i)) (t (next i)) := by
      unfold S
      rw [hq i]
      exact (gap i).2 _ _ hz
    exact DrawingFacts.unique (hl (next i)) (hr i)
      (left (next i) ⟨z,hz',rfl⟩) (right i ⟨z,hz,rfl⟩)
  have constant (i j) (hi : q i = x) (hj : q j = x) (le : t i ≤ t j) : w (L i) = w (L j) := by
    let A := {k | q k = x ∧ t k ≤ t j ∧ w (L k) = w (L i)}
    obtain ⟨k,⟨hk,bound,good⟩,best⟩ := Set.exists_max_image A t A.toFinite ⟨i,hi,le,rfl⟩
    rcases bound.eq_or_lt with eqt|lt
    · have eq' : k = j := by
        apply (bij k).injOn (show k ∈ {a | q a = q k} from rfl)
          (show j ∈ {a | q a = q k} from hj.trans hk.symm)
        rw [← ht,← ht,eqt]
      exact good.symm.trans (congrArg (w ∘ L) eq')
    have tj : ray (t j) ∈ D (q k) := by
      rw [hk,← hj]
      exact (hb j).2.2.1
    have step : b k ≤ t j := le_of_not_gt fun h ↦ (hb k).2.2.2.2 _ ⟨lt,h⟩ tj
    have bounds (a) : t a ∈ Set.Ioc (-π) π := by
      rw [angles]
      exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
    have hit : t (next k) = b k := Circle.exp_injOn_Ioc (by linarith : π - -π ≤ 2*π)
      (bounds _) ⟨(bounds k).1.trans (hb k).1,step.trans (bounds j).2⟩
      (Subtype.ext ((ht (next k)).trans (hu k)))
    have add : next k ∈ A := by
      refine ⟨(hq k).trans hk,hit.le.trans step,?_⟩
      rw [linked]
      exact (same _ _ hk _ (by rw [eq]; exact .inr rfl) _ (by rw [eq]; exact .inl rfl)).trans good
    exact ((hb k).1.not_ge (hit.symm.le.trans (best _ add))).elim
  by_cases used : ∃ i, q i = x
  · obtain ⟨i,hi⟩ := used
    refine ⟨w (L i),fun e b he l hl ↦ ?_⟩
    let j := (e,b)
    have eq' : w (L j) = w (L i) := (le_total (t j) (t i)).elim
      (constant j i he hi) (fun le ↦ (constant i j hi he le).symm)
    have mem : L j ∈ faces j.1 := by rw [eq]; exact .inl rfl
    exact (same e b he l hl _ mem).trans eq'
  exact ⟨0,fun e b he ↦ (used ⟨(e,b),he⟩).elim⟩

end

section

open Shared Shared.Angular Shared.Transport
open Shared.PairRepair (after)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_fan [Fintype U] [Fintype E] {a b : E → U} {c d : E → J}
    {v : U → ℂ} {P : E → PlaneWall.PolygonalPath}
    (draw : PlaneWall.Drawing (fun e t ↦ if t then b e else a e) v P)
    {faces : E → Set (Set Sphere)}
    (vertex : PlaneWall.VertexSectors (fun e t ↦ if t then b e else a e) v P faces)
    (g : J → Set Sphere) (inj : Injective g)
    (eq : ∀ e, faces e = {g (c e),g (d e)}) (x : U) (f : Bits J)
    (same : ∀ e, incident a b x e → f (c e) = f (d e)) : ∃ z, Angular.uniform a b c d x f z := by
  let w := Function.extend g f (fun _ ↦ 0)
  have ev (j) : w (g j) = f j := inj.extend_apply _ _ _
  have flat (e) (t : Bool) (h : (if t then b e else a e) = x) :
      ∀ l ∈ faces e, ∀ r ∈ faces e, w l = w r := by
    have inc : incident a b x e := by cases t <;> simp [incident] at h ⊢ <;> tauto
    rw [eq]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> simp [ev,same _ inc]
  obtain ⟨z,hz⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_rotation draw vertex x w flat
  refine ⟨z,fun e he ↦ ?_⟩
  obtain ⟨t,ht⟩ : ∃ t : Bool, (if t then b e else a e) = x := by
    rcases he with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  rw [← ev,← ev]
  exact ⟨hz e t ht _ (by rw [eq]; exact .inl rfl),hz e t ht _ (by rw [eq]; exact .inr rfl)⟩

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_after (n : ℕ) : Injective (after n) := by
  intro x y he
  have a := DrawingFacts.nextValue x
  have b := DrawingFacts.nextValue y
  change next n x = next n y at he
  rw [he] at a
  omega

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_atlas [Fintype U] [Fintype E] [Fintype J] {m : ℕ}
    (a b : E → U) (p : Fin (n+1) ⊕ Fin (m+1) → U) (ip : Injective p)
    (c d : E → J) (q : Fin (n+1) ⊕ Fin (m+1) → J)
    (cert : Transport.Sphere (starts a p) (ends b p (after n) (after m))
      (faces c q) (caps _ _ d))
    (fan : ∀ x (f : Bits (J ⊕ Bool)),
      (∀ e, incident (starts a p) (ends b p (after n) (after m)) x e →
        f (faces c q e) = f (caps _ _ d e)) →
      ∃ z, Angular.uniform (starts a p) (ends b p (after n) (after m)) (faces c q) (caps _ _ d) x f z) :
    Angular.Atlas a b (p ∘ Sum.inl) (p ∘ Sum.inr) c d (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  have eta {A : Type} (g : Fin (n+1) ⊕ Fin (m+1) → A) :
      Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) = g := by funext i; cases i <;> rfl
  refine ⟨by rw [eta,eta]; exact cert,?_⟩
  intro x f same
  let A := starts a p
  let B := ends b p (after n) (after m)
  let C := faces c q
  let D := caps (Fin (n+1)) (Fin (m+1)) d
  let z := if h : ∃ i, p i = x then f (q h.choose) else 0
  let w : Bits (J ⊕ Bool) := Sum.elim f (fun _ ↦ z)
  have outgoing (e) (h : A e = x) : w (C e) = w (D e) := by
    cases e with
    | inl e => exact same e (.inl h)
    | inr i =>
      have hit : ∃ j, p j = x := ⟨i,h⟩
      have eq : z = f (q i) := (dite_eq_left hit).trans
        (congrArg (fun j ↦ f (q j)) (ip (hit.choose_spec.trans (Eq.symm h))))
      cases i <;> exact eq.symm
  have incoming : Injective (p ∘ Sum.map (after n) (after m)) :=
    ip.comp (by
      rintro (u|u) (v|v) <;> simp [
        (graphicAmalgamAtDeepDiskOrApexGrid_aux_after n).eq_iff,(graphicAmalgamAtDeepDiskOrApexGrid_aux_after m).eq_iff])
  have even : star A B x ⬝ᵥ Clique.cuts C D w = 0 := by
    have mem : star A B x ∈ WallGraph.graph A B := ⟨_,rfl⟩
    rw [(sphereDual ..).mp cert,Binary.mem_dual] at mem
    rw [dotProduct_comm]
    exact mem _ ⟨w,rfl⟩
  have ok (e) (h : incident A B x e) : w (C e) = w (D e) := by
    by_cases first : A e = x
    · exact outgoing e first
    have last : B e = x := h.resolve_left first
    cases e with
    | inl e => exact same e (.inr last)
    | inr i =>
      have zero (e) (ne : e ≠ .inr i) : star A B x e * Clique.cuts C D w e = 0 := by
        by_cases hx : incident A B x e
        · have eq : w (C e) = w (D e) := by
            rcases hx with hx|hx
            · exact outgoing _ hx
            cases e with
            | inl e => exact same e (.inr hx)
            | inr j => exact (ne (congrArg Sum.inr (incoming (hx.trans last.symm)))).elim
          change _ * (w (C e) + w (D e)) = 0
          rw [eq,show ∀ u : ZMod 2, u+u = 0 by decide,mul_zero]
        have h₁ : A e ≠ x := fun k ↦ hx (.inl k)
        have h₂ : B e ≠ x := fun k ↦ hx (.inr k)
        simp [Transport.star,Clique.cuts,h₁,h₂]
      unfold dotProduct at even
      rw [Finset.sum_eq_single (.inr i) (fun j _ ne ↦ zero j ne) (by simp)] at even
      have one : Transport.star A B x (.inr i) = 1 := by
        simp [Transport.star,Clique.cuts,first,last]
      rw [one,one_mul] at even
      exact (show ∀ u v : ZMod 2, u+v = 0 → u = v by decide) _ _ even
  obtain ⟨y,hy⟩ := fan x w ok
  exact ⟨y,fun e he ↦ hy (.inl e) he,fun j hj ↦ (hy (.inr (.inl j)) (.inl hj)).1⟩

end

section

open PlaneWall Set
open BinaryCharts (SideOnFace)
open scoped Topology

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_sides {A D : Set Sphere} (d : IsClosed D)
    (p : IsPreconnected A) (off : Disjoint A (frontier D)) :
    A ⊆ interior D ∨ A ⊆ Dᶜ := by
  apply p.subset_or_subset isOpen_interior d.isOpen_compl
    (disjoint_left.mpr (fun _ h k ↦ k (interior_subset h)))
  intro x hx
  by_cases h : x ∈ D
  · exact .inl (by
      by_contra k
      exact disjoint_left.mp off hx ((mem_frontier_iff_notMem_interior h).mpr k))
  exact .inr h

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_touch {P : PolygonalPath} {b : Bool} {R : Set Sphere}
    (hr : SideOnFace P b R) : (DrawingFacts.mid P : Sphere) ∈ closure R := by
  obtain ⟨r,hr,inD⟩ := hr
  let f (t : ℝ) : Sphere := ↑(DrawingFacts.mid P + t •
    (if b then Complex.I * (P.w 1 - P.w 0) else -(Complex.I * (P.w 1 - P.w 0))))
  have cont : Continuous f := OnePoint.continuous_coe.comp (by fun_prop :
    Continuous fun t : ℝ ↦ DrawingFacts.mid P + t •
      (if b then Complex.I * (P.w 1 - P.w 0) else -(Complex.I * (P.w 1 - P.w 0))))
  have mem : f 0 ∈ closure R := by
    apply isClosed_closure.mem_of_tendsto
      (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact subset_closure (inD t ht)
  simpa [f] using mem

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_where {A : Set ℂ} {K R : Set Sphere} (closed : IsClosed K)
    (bd : frontier K ⊆ liftPlane A) (face : Side A R)
    {P : PolygonalPath} {b : Bool} (onSide : SideOnFace P b R)
    (away : (DrawingFacts.mid P : Sphere) ∉ frontier K) :
    R ⊆ Kᶜ ↔ (DrawingFacts.mid P : Sphere) ∉ K := by
  have mem := graphicAmalgamAtDeepDiskOrApexGrid_aux_touch onSide
  constructor
  · intro h k
    exact away ⟨subset_closure k,by
      rw [interior_eq_compl_closure_compl]
      exact fun out ↦ out (closure_mono h mem)⟩
  intro miss
  have side := DrawingFacts.component (C := liftPlane A) (S := R) face
  refine (graphicAmalgamAtDeepDiskOrApexGrid_aux_sides closed side.2.isPreconnected
    (disjoint_left.mpr (fun _ h k ↦ side.1 h (bd k)))).resolve_left ?_
  exact fun h ↦ miss (closure_minimal (h.trans interior_subset) closed mem)

end

section

open Shared

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_ribbon [Fintype U] [Fintype E] {m : ℕ} (a b : E → U)
    (p : Fin (n+1) ⊕ Fin (m+1) → U) (Z : Set (Set E)) :=
  ∃ (J : Type) (_ : Fintype J) (c d : E → J) (q : Fin (n+1) ⊕ Fin (m+1) → J),
    Angular.Atlas a b (p ∘ Sum.inl) (p ∘ Sum.inr) c d (q ∘ Sum.inl) (q ∘ Sum.inr) ∧
      ∀ S ∈ Z, Surface.Seam c d Set.univ (q ∘ Sum.inl) (q ∘ Sum.inr) S

end

section

open PlaneWall
open Shared.Transport (Annulus starts ends faces caps)
open Shared.PairRepair (after)
open BinaryCharts (SideOnFace)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_label [Fintype U] [Fintype E] {m : ℕ} (a b : E → U)
    (p : Fin (n+1) ⊕ Fin (m+1) → U)
    (v : U → ℂ) (P : E ⊕ Fin (n+1) ⊕ Fin (m+1) → PolygonalPath)
    (draw : PlaneWall.Drawing (fun e t ↦
      if t then ends b p (after n) (after m) e else starts a p e) v P)
    (H : E ⊕ Fin (n+1) ⊕ Fin (m+1) → Bool → Set Sphere)
    (sides : ∀ e t, Face v P (H e t) ∧ SideOnFace (P e) t (H e t))
    (R S : Set Sphere) (hr : Face v P R) (hs : Face v P S) (ne : R ≠ S)
    (free : ∀ e t, H (.inl e) t ≠ R ∧ H (.inl e) t ≠ S)
    (ip : Injective p)
    (vertex : VertexSectors (fun e t ↦
      if t then ends b p (after n) (after m) e else starts a p e) v P (fun e ↦ {H e true,H e false}))
    (Z : Set (Set E))
    (separate : ∀ L ∈ Z, ∃ K : Set Sphere, IsClosed K ∧
      frontier K ⊆ liftPlane (locus (drawingParts P) ∪ Set.range v) ∧
      (∀ i, (DrawingFacts.mid (P (.inr (.inl i))) : Sphere) ∉ K) ∧
      (∀ i, (DrawingFacts.mid (P (.inr (.inr i))) : Sphere) ∈ interior K) ∧
      (∀ e ∉ L, (DrawingFacts.mid (P (.inl e)) : Sphere) ∉ frontier K))
    (one : ∀ i, ∃ t, H (.inr i) t = Sum.elim (fun _ ↦ R) (fun _ ↦ S) i ∧
      H (.inr i) (!t) ≠ R ∧ H (.inr i) (!t) ≠ S) : graphicAmalgamAtDeepDiskOrApexGrid_aux_ribbon a b p Z := by
  let J := {f : Set Sphere // f ∈ Set.range (uncurry H) ∧ f ≠ R ∧ f ≠ S}
  have fin : {f : Set Sphere | f ∈ Set.range (uncurry H) ∧ f ≠ R ∧ f ≠ S}.Finite :=
    (Set.finite_range _).subset (fun _ h ↦ h.1)
  let _ : Fintype J := fin.fintype
  let g := Sum.elim (Subtype.val : J → Set Sphere) (fun t : Bool ↦ if t then S else R)
  have inj : Injective g := by
    rintro (x|(_|_)) (y|(_|_)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (x.2.2.1 h).elim
    · exact (x.2.2.2 h).elim
    · exact (y.2.2.1 h.symm).elim
    · rfl
    · exact (ne h).elim
    · exact (y.2.2.2 h.symm).elim
    · exact (ne h.symm).elim
    · rfl
  have hf : ∀ j, Face v P (g j) := by
    rintro (⟨_,⟨⟨e,t⟩,rfl⟩,_⟩|(_|_))
    · exact (sides e t).1
    · exact hr
    exact hs
  let c (e : E) (t : Bool) : J := ⟨H (.inl e) t,⟨(.inl e,t),rfl⟩,free e t⟩
  choose r hit miss using one
  let q (i) : J := ⟨H (.inr i) (!(r i)),⟨(.inr i,!(r i)),rfl⟩,miss i⟩
  let C := faces (fun e ↦ c e true) q
  let D := caps (Fin (n+1)) (Fin (m+1)) (fun e ↦ c e false)
  have matchUp (z) : (H z true = g (C z) ∧ H z false = g (D z)) ∨
      (H z true = g (D z) ∧ H z false = g (C z)) := by
    revert z
    rintro (e|i)
    · exact .inl ⟨rfl,rfl⟩
    have side : H (.inr i) (r i) = g (caps (Fin (n+1)) (Fin (m+1))
        (fun e ↦ c e false) (.inr i)) := by
      rw [hit]
      cases i <;> rfl
    have other : H (.inr i) (!(r i)) = g (faces (fun e ↦ c e true) q (.inr i)) := rfl
    cases h : r i <;> rw [h] at side other
    · exact .inl ⟨other,side⟩
    exact .inr ⟨side,other⟩
  have same (z) : {H z true,H z false} = ({g (C z),g (D z)} : Set (Set Sphere)) := by
    rcases matchUp z with ⟨l,h⟩|⟨l,h⟩ <;> rw [l,h]
    exact Set.pair_comm ..
  have cert := DrawingFacts.cert _ _ C D v P draw g inj hf H sides matchUp
  refine ⟨J,inferInstance,fun e ↦ c e true,fun e ↦ c e false,q,
    graphicAmalgamAtDeepDiskOrApexGrid_aux_atlas a b p ip _ _ q cert (graphicAmalgamAtDeepDiskOrApexGrid_aux_fan draw vertex g inj same),?_⟩
  intro L hL
  obtain ⟨K,closed,bd,outer,inner,avoid⟩ := separate L hL
  let w (j : J) : ZMod 2 := if j.val ⊆ Kᶜ then 1 else 0
  have whereSide (e t) := graphicAmalgamAtDeepDiskOrApexGrid_aux_where closed bd (sides e t).1 (sides e t).2
  refine ⟨w,?_,?_,?_⟩
  · funext i
    have off : (DrawingFacts.mid (P (.inr (.inl i))) : Sphere) ∉ frontier K :=
      fun h ↦ outer i (closed.frontier_subset h)
    exact ite_eq_left ((whereSide _ (!(r (.inl i))) off).mpr (outer i))
  · funext i
    have off : (DrawingFacts.mid (P (.inr (.inr i))) : Sphere) ∉ frontier K :=
      fun h ↦ h.2 (inner i)
    exact ite_eq_right (fun h ↦ (whereSide _ (!(r (.inr i))) off).mp h (interior_subset (inner i)))
  intro e _ he
  change (if H (.inl e) true ⊆ Kᶜ then (1 : ZMod 2) else 0) =
    if H (.inl e) false ⊆ Kᶜ then 1 else 0
  rw [whereSide _ true (avoid e he),whereSide _ false (avoid e he)]

end

section

open PlaneWall
open Shared.Transport (Annulus starts ends)
open Shared.PairRepair (after)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_augmented [Fintype E] [Fintype U] {m : ℕ}
    {v : U → ℂ} (a b : E → U) (o : Fin (n+1) → U) (i : Fin (m+1) → U)
    {P : E → PolygonalPath} {Q : Fin (n+1) → PolygonalPath} {R : Fin (m+1) → PolygonalPath}
    (base : PlaneWall.Drawing (fun e t ↦ if t then b e else a e) v P)
    (outer : PlaneWall.Drawing (DrawingFacts.cycle n) (v ∘ o) Q)
    (inner : PlaneWall.Drawing (DrawingFacts.cycle m) (v ∘ i) R)
    (D D' : Set Sphere) (hd : ClosedDisk D) (hd' : ClosedDisk D') (dis : Disjoint D D')
    (rim : liftPlane (locus (drawingParts Q) ∪ Set.range (v ∘ o)) = frontier D)
    (rim' : liftPlane (locus (drawingParts R) ∪ Set.range (v ∘ i)) = frontier D')
    (sub : liftPlane (locus (drawingParts P) ∪ Set.range v) ⊆ annulus D D')
    (meet : liftPlane (locus (drawingParts P) ∪ Set.range v) ∩ frontier D ⊆
      Set.range (fun j ↦ (v (o j) : Sphere)))
    (meet' : liftPlane (locus (drawingParts P) ∪ Set.range v) ∩ frontier D' ⊆
      Set.range (fun j ↦ (v (i j) : Sphere))) :
    ∀ Z : Set (Set E), (∀ L ∈ Z, ∃ K : Set Sphere, IsClosed K ∧ Disjoint D K ∧
      D' ⊆ interior K ∧ frontier K ⊆ liftPlane (locus (drawingParts P) ∪ Set.range v) ∧
      ∀ e ∉ L, liftPlane (locus (P e).parts) ∩ frontier K ⊆ Set.range (fun u ↦ (v u : Sphere))) →
    graphicAmalgamAtDeepDiskOrApexGrid_aux_ribbon a b (Sum.elim o i) Z := by
  intro Z bar
  have left (z) (j) (h : z ∈ locus (Q j).parts) : (z : Sphere) ∈ frontier D := by
    rw [← rim]
    exact ⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨j,h⟩),rfl⟩
  have right (z) (j) (h : z ∈ locus (R j).parts) : (z : Sphere) ∈ frontier D' := by
    rw [← rim']
    exact ⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨j,h⟩),rfl⟩
  have dl := DrawingFacts.more base.1.1 o outer fun j u h ↦ by
    obtain ⟨k,hk⟩ := meet ⟨⟨_,.inr ⟨u,rfl⟩,rfl⟩,left _ j h⟩
    exact ⟨k,base.1.1 (OnePoint.coe_injective hk)⟩
  have dr := DrawingFacts.more base.1.1 i inner fun j u h ↦ by
    obtain ⟨k,hk⟩ := meet' ⟨⟨_,.inr ⟨u,rfl⟩,rfl⟩,right _ j h⟩
    exact ⟨k,base.1.1 (OnePoint.coe_injective hk)⟩
  have dlr := DrawingFacts.union dl dr fun j k z h ↦ False.elim
    (Set.disjoint_left.mp dis ((DrawingFacts.cap hd).1.frontier_subset (left z j h.1))
      ((DrawingFacts.cap hd').1.frontier_subset (right z k h.2)))
  let A := Sum.elim P (Sum.elim Q R)
  let p := Sum.elim o i
  have drawn := DrawingFacts.union base dlr (by
    rintro e (j|j) z ⟨he,hj⟩
    · obtain ⟨k,hk⟩ := meet ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,he⟩),rfl⟩,left z j hj⟩
      exact ⟨o k,OnePoint.coe_injective hk⟩
    obtain ⟨k,hk⟩ := meet' ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,he⟩),rfl⟩,right z j hj⟩
    exact ⟨i k,OnePoint.coe_injective hk⟩)
  have draw : PlaneWall.Drawing (fun e t ↦
      if t then ends b p (after n) (after m) e else starts a p e) v A := by
    convert drawn using 1
    funext e t
    rcases e with e|j|j <;> cases t <;> rfl
  let X := locus (drawingParts A) ∪ Set.range v
  have enlarge : frontier D ⊆ liftPlane X := by
    rw [← rim]
    apply Set.image_mono
    rintro z (h|⟨j,rfl⟩)
    · obtain ⟨k,hk⟩ := (DrawingFacts.memLocus _).mp h
      exact .inl ((DrawingFacts.memLocus _).mpr ⟨.inr (.inl k),hk⟩)
    exact .inr ⟨o j,rfl⟩
  have enlarge' : frontier D' ⊆ liftPlane X := by
    rw [← rim']
    apply Set.image_mono
    rintro z (h|⟨j,rfl⟩)
    · obtain ⟨k,hk⟩ := (DrawingFacts.memLocus _).mp h
      exact .inl ((DrawingFacts.memLocus _).mpr ⟨.inr (.inr k),hk⟩)
    exact .inr ⟨i j,rfl⟩
  have ub : liftPlane X ⊆ annulus D D' := by
    rintro _ ⟨z,h,rfl⟩
    rcases h with h|h
    · obtain ⟨e,he⟩ := (DrawingFacts.memLocus _).mp h
      rcases e with e|j|j
      · exact sub ⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,he⟩),rfl⟩
      · have l := left _ j he
        exact fun hz ↦ hz.elim l.2 (fun x ↦ Set.disjoint_left.mp dis
          ((DrawingFacts.cap hd).1.frontier_subset l) (interior_subset x))
      have r := right _ j he
      exact fun hz ↦ hz.elim (fun x ↦ Set.disjoint_left.mp dis (interior_subset x)
        ((DrawingFacts.cap hd').1.frontier_subset r)) r.2
    exact sub ⟨z,.inr h,rfl⟩
  have free : Disjoint (interior D) (liftPlane X) :=
    Set.disjoint_left.mpr fun _ h k ↦ ub k (.inl h)
  have free' : Disjoint (interior D') (liftPlane X) :=
    Set.disjoint_left.mpr fun _ h k ↦ ub k (.inr h)
  obtain ⟨faces,hf,vertex⟩ := planeLocalStructure.2 _ _ _ draw
  obtain ⟨H,side⟩ := DrawingFacts.faces draw hf
  have away (e t) (d) (disk : ClosedDisk d) (no : Disjoint (interior d) (liftPlane X))
      (avoid : ∀ z ∈ locus (A e).parts, (z : Sphere) ∈ frontier d → z ∈ Set.range v) :
      H e t ≠ interior d := by
    apply DrawingFacts.capOff disk ((side e).2 t).2
    intro hx
    have hy : (DrawingFacts.mid (A e) : Sphere) ∈ liftPlane X :=
      ⟨_,.inl ((DrawingFacts.memLocus _).mpr ⟨e,(DrawingFacts.edgeMidpoint draw e).1⟩),rfl⟩
    have hh : (DrawingFacts.mid (A e) : Sphere) ∉ interior d := fun h ↦ Set.disjoint_left.mp no h hy
    obtain ⟨q,hq⟩ := avoid _ (DrawingFacts.edgeMidpoint draw e).1 ((mem_frontier_iff_notMem_interior hx).mpr hh)
    exact (DrawingFacts.off draw e).1 _ hq.symm
  have inj : Injective p := by
    have out (j) : (v (o j) : Sphere) ∈ D := (DrawingFacts.cap hd).1.frontier_subset
      (by rw [← rim]; exact ⟨_,.inr ⟨j,rfl⟩,rfl⟩)
    have inn (j) : (v (i j) : Sphere) ∈ D' := (DrawingFacts.cap hd').1.frontier_subset
      (by rw [← rim']; exact ⟨_,.inr ⟨j,rfl⟩,rfl⟩)
    rintro (j|j) (k|k) e
    · exact congrArg Sum.inl (outer.1.1 (congrArg v e))
    · change o j = i k at e
      exact (Set.disjoint_left.mp dis (out j) (e.symm ▸ inn k)).elim
    · change i j = o k at e
      exact (Set.disjoint_left.mp dis (out k) (e ▸ inn j)).elim
    exact congrArg Sum.inr (inner.1.1 (congrArg v e))
  rw [show faces = fun e ↦ {H e true,H e false} from funext fun e ↦ (side e).1] at vertex
  refine graphicAmalgamAtDeepDiskOrApexGrid_aux_label a b p v A draw H (fun e ↦ (side e).2) _ _
    (DrawingFacts.capSide hd enlarge free) (DrawingFacts.capSide hd' enlarge' free') ?_ ?_ inj vertex Z ?_ ?_
  · obtain ⟨z,hz⟩ := (DrawingFacts.component (DrawingFacts.cap hd).2.2.2).2.nonempty
    exact fun eq ↦ Set.disjoint_left.mp dis (interior_subset hz) (interior_subset (eq ▸ hz))
  · intro e t
    constructor
    · apply away _ _ D hd free
      intro z hz h
      obtain ⟨k,hk⟩ := meet ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,hz⟩),rfl⟩,h⟩
      exact ⟨o k,OnePoint.coe_injective hk⟩
    apply away _ _ D' hd' free'
    intro z hz h
    obtain ⟨k,hk⟩ := meet' ⟨⟨z,.inl ((DrawingFacts.memLocus _).mpr ⟨e,hz⟩),rfl⟩,h⟩
    exact ⟨i k,OnePoint.coe_injective hk⟩
  · intro L hL
    obtain ⟨K,closed,apart,into,bd,off⟩ := bar L hL
    refine ⟨K,closed,?_,?_,?_,?_⟩
    · apply bd.trans
      apply Set.image_mono
      rintro z (h|h)
      · obtain ⟨j,hj⟩ := (DrawingFacts.memLocus _).mp h
        exact .inl ((DrawingFacts.memLocus _).mpr ⟨.inl j,hj⟩)
      exact .inr h
    · intro j
      exact Set.disjoint_left.mp apart ((DrawingFacts.cap hd).1.frontier_subset
        (left _ j (DrawingFacts.edgeMidpoint draw (.inr (.inl j))).1))
    · intro j
      exact into ((DrawingFacts.cap hd').1.frontier_subset (right _ j (DrawingFacts.edgeMidpoint draw (.inr (.inr j))).1))
    intro e he hit
    obtain ⟨z,hz⟩ := off e he ⟨⟨_,(DrawingFacts.edgeMidpoint draw (.inl e)).1,rfl⟩,hit⟩
    exact (DrawingFacts.off draw (.inl e)).1 z (OnePoint.coe_injective hz).symm
  rintro (j|j)
  · obtain ⟨t,h,k⟩ := DrawingFacts.capUnique hd enlarge free _ Q outer rim j _
      ((side (.inr (.inl j))).2)
    refine ⟨_,h,k,away _ _ _ hd' free' ?_⟩
    exact fun z hz h ↦ False.elim (Set.disjoint_left.mp dis
      ((DrawingFacts.cap hd).1.frontier_subset (left z j hz)) ((DrawingFacts.cap hd').1.frontier_subset h))
  obtain ⟨t,h,k⟩ := DrawingFacts.capUnique hd' enlarge' free' _ R inner rim' j _
    ((side (.inr (.inr j))).2)
  refine ⟨_,h,away _ _ _ hd free ?_,k⟩
  exact fun z hz h ↦ False.elim (Set.disjoint_left.mp dis
    ((DrawingFacts.cap hd).1.frontier_subset h) ((DrawingFacts.cap hd').1.frontier_subset (right z j hz)))

end

section

open Shared Shared.Angular
open Shared.Transport (starts ends)
open Shared.PairRepair (after)

variable {V : Type} {m : ℕ}

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_include [Fintype V] [Fintype U] [Fintype E] [Fintype J]
    {a b : E → V} {c d : E → J}
    {p : Fin (n+1) → V} {y : Fin (m+1) → V}
    {q : Fin (n+1) → J} {r : Fin (m+1) → J}
    (ι : V ↪ U) (data : Atlas a b p y c d q r) :
    Atlas (ι ∘ a) (ι ∘ b) (ι ∘ p) (ι ∘ y) c d q r := by
  constructor
  · apply (Transport.sphereDual ..).mpr
    rw [← (Transport.sphereDual ..).mp data.sphere]
    let s := starts a (Sum.elim p y)
    let t := ends b (Sum.elim p y) (after n) (after m)
    have l : starts (ι ∘ a) (Sum.elim (ι ∘ p) (ι ∘ y)) = ι ∘ s := by
      funext e; rcases e with _|_|_ <;> rfl
    have k : ends (ι ∘ b) (Sum.elim (ι ∘ p) (ι ∘ y)) (after n) (after m) = ι ∘ t := by
      funext e; rcases e with _|_|_ <;> rfl
    rw [l,k]
    ext w
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u ∘ ι,rfl⟩
    rintro ⟨u,rfl⟩
    refine ⟨Function.extend ι u 0,?_⟩
    funext e
    exact congrArg₂ (fun x y : ZMod 2 ↦ x+y) (ι.injective.extend_apply u 0 (s e))
      (ι.injective.extend_apply u 0 (t e))
  intro x f h
  by_cases mem : x ∈ Set.range ι
  · obtain ⟨v,rfl⟩ := mem
    obtain ⟨z,hz,atp⟩ := data.fan v f (fun e he ↦ h e (he.imp (congrArg ι) (congrArg ι)))
    exact ⟨z,fun e he ↦ hz _ (he.imp (fun h ↦ ι.injective h) (fun h ↦ ι.injective h)),
      fun j h ↦ atp j (ι.injective h)⟩
  exact ⟨0,fun e he ↦ (he.elim (fun l ↦ mem ⟨_,l⟩) (fun l ↦ mem ⟨_,l⟩)).elim,
    fun j he ↦ (mem ⟨_,he⟩).elim⟩

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_unrestrict [Fintype E] [Fintype U]
    (a b : E → U) (H : Set E) (p : Fin (n+1) → U) (y : Fin (m+1) → U)
    (Z : Set (Set E))
    (ribbon : graphicAmalgamAtDeepDiskOrApexGrid_aux_ribbon (Terrace.sub a H) (Terrace.sub b H) (Sum.elim p y)
      ((fun L ↦ (Subtype.val : H → E) ⁻¹' L) '' Z)) :
    Surface.Band a b H p y Z := by
  obtain ⟨J,fin,c,d,q,atlas,seam⟩ := ribbon
  let lift (g : H → J) := Function.extend (Subtype.val : H → E) g (fun _ ↦ q (.inl 0))
  have back (g : H → J) : Terrace.sub (lift g) H = g :=
    funext fun j ↦ Subtype.val_injective.extend_apply g (fun _ ↦ q (.inl 0)) j
  refine ⟨J,fin,lift c,lift d,q ∘ Sum.inl,q ∘ Sum.inr,?_,?_⟩
  · apply (Surface.atlasTest ..).mpr
    rw [back,back]
    exact atlas
  intro L hL
  obtain ⟨f,hq,hr,hf⟩ := seam _ (Set.mem_image_of_mem _ hL)
  refine ⟨f,hq,hr,?_⟩
  intro e he hn
  change f (Terrace.sub (lift c) H ⟨e,he⟩) = f (Terrace.sub (lift d) H ⟨e,he⟩)
  rw [back,back]
  exact hf _ trivial hn

end

section

open Set PlaneWall

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_rimDraw (L : Disk.Drawing G) (poly : L.polygonal)
    (w : U → ℂ) (base : ∀ u, (w u : Sphere) = L.atV u) (C : Cycle G) :
    ∃ Q, PlaneWall.Drawing (DrawingFacts.cycle C.last) (w ∘ C.v) Q ∧
      liftPlane (locus (drawingParts Q) ∪ range (w ∘ C.v)) = C.trace L := by
  have inj : Injective w := fun x y h ↦ L.atV.injective
    ((base x).symm.trans ((congrArg (OnePoint.some : ℂ → Sphere) h).trans (base y)))
  have sh (j) : if id j = next C.last j then
      Curve (L.edge (C.e j)) ∧ ((w ∘ C.v) (id j) : Sphere) ∈ L.edge (C.e j)
      else Arc (L.edge (C.e j)) ((w ∘ C.v) (id j)) ((w ∘ C.v) (next C.last j)) := by
    simp only [id_eq,comp_apply,base]
    split
    · rename_i eq
      have same : G.tail (C.e j) = G.head (C.e j) ∧ G.tail (C.e j) = C.v j := by
        have hj := C.joins j
        rw [← eq] at hj
        rcases hj with ⟨a,b⟩|⟨a,b⟩ <;> exact ⟨a.trans b.symm,a⟩
      have h := L.shape (C.e j)
      rw [ite_eq_left same.1,same.2] at h
      exact h
    rename_i ne
    exact DrawingFacts.edge L (C.joins j) (C.v.injective.ne ne)
  have atV : (fun j ↦ ((w ∘ C.v) j : Sphere)) = L.atV ∘ C.v := by
    funext j; exact base _
  have vert (j u) (h : ((w ∘ C.v) u : Sphere) ∈ L.edge (C.e j)) :
      u = id j ∨ u = next C.last j := by
    rw [comp_apply,base] at h
    exact (DrawingFacts.vertexOnEdge L (C.joins j) _ h).imp (fun p ↦ C.v.injective p) (fun p ↦ C.v.injective p)
  have meet (i j) (ne : i ≠ j) :
      L.edge (C.e i) ∩ L.edge (C.e j) ⊆ range (fun j ↦ ((w ∘ C.v) j : Sphere)) := by
    rw [atV]
    intro x hx
    obtain ⟨u,rfl⟩ := L.intersections _ _ (C.e.injective.ne ne) hx
    obtain ⟨k,rfl⟩ := (DrawingFacts.ring_trace L C _).mp (mem_iUnion.mpr ⟨i,hx.1⟩)
    exact ⟨k,rfl⟩
  obtain ⟨Q,draw,_,im⟩ := DrawingFacts.draw id (next C.last) (w ∘ C.v) (inj.comp C.v.injective)
    (L.edge ∘ C.e) (fun j ↦ by
      have h := sh j
      split_ifs at h ⊢ <;> exact h) vert meet (fun j ↦ ⟨_,poly.2 (C.e j),Subset.rfl⟩)
  refine ⟨Q,draw,?_⟩
  rw [im,atV]
  apply union_eq_self_of_subset_left
  rintro _ ⟨j,rfl⟩
  exact (DrawingFacts.ring_trace L C _).mpr (mem_range_self j)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_meetCycle (L : Disk.Drawing G) (C : Cycle G)
    (V : Set U) {X : Type} (e : X → E) (avoid : ∀ j, e j ∉ range C.e) :
    (range (fun v : V ↦ L.atV v) ∪ ⋃ j, L.edge (e j)) ∩ C.trace L ⊆ range (L.atV ∘ C.v) := by
  rintro x ⟨mem,bd⟩
  have hit : x ∈ range L.atV := by
    rcases mem with ⟨v,rfl⟩|mem
    · exact mem_range_self v.val
    obtain ⟨j,hj⟩ := mem_iUnion.mp mem
    obtain ⟨i,hi⟩ := mem_iUnion.mp bd
    exact L.intersections _ _ (fun eq ↦ avoid j ⟨i,eq.symm⟩) ⟨hj,hi⟩
  obtain ⟨x,rfl⟩ := hit
  obtain ⟨j,rfl⟩ := (DrawingFacts.ring_trace L C _).mp bd
  exact ⟨j,rfl⟩

end

section

open Set PlaneWall Shared

variable {X : Type}

-- Restrict to the visible vertices before adjoining the two boundary
-- cycles. An intermediate cycle is retained as a set of physical edges.
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_surface [Fintype U] [Fintype X]
    (a b : X → U) (L : Disk.Drawing G) (poly : L.polygonal)
    (D D' : Set Sphere) (outer inner : Cycle G) (hd : ClosedDisk D) (hd' : ClosedDisk D')
    (rim : outer.trace L = frontier D) (rim' : inner.trace L = frontier D') (dis : Disjoint D D')
    (e : X ↪ E) (ha : a = G.tail ∘ e) (hb : b = G.head ∘ e)
    (within : ∀ j, L.edge (e j) ⊆ annulus D D')
    (avoid : ∀ j, e j ∉ range outer.e) (avoid' : ∀ j, e j ∉ range inner.e)
    (Z : Set (Set X)) (bar : ∀ S ∈ Z, ∃ K : Set Sphere, IsClosed K ∧ Disjoint D K ∧
      D' ⊆ interior K ∧ frontier K ⊆ ⋃ j ∈ S, L.edge (e j)) :
    graphicAmalgamAtDeepDiskOrApexGrid_aux_ribbon a b (Sum.elim outer.v inner.v) Z := by
  subst a b
  choose w hw using poly.1
  have base (x) := (hw x).symm
  let V := {x | L.atV x ∈ annulus D D'}
  let ι : V ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  let v := w ∘ ι
  have vert (x : V) : (v x : Sphere) = L.atV x := base _
  have iv : Injective v := by
    intro x y h
    exact Subtype.ext (L.atV.injective ((vert x).symm.trans
      ((congrArg (OnePoint.some : ℂ → Sphere) h).trans (vert y))))
  let a (j : X) : V := ⟨G.tail (e j),within j (DrawingFacts.ring_contains L _).1⟩
  let b (j : X) : V := ⟨G.head (e j),within j (DrawingFacts.ring_contains L _).2⟩
  have sh (j) : if a j = b j then Curve (L.edge (e j)) ∧ (v (a j) : Sphere) ∈ L.edge (e j)
      else Arc (L.edge (e j)) (v (a j)) (v (b j)) := by
    have h := L.shape (e j)
    rw [vert,vert]
    split
    · rename_i eq
      rw [ite_eq_left (show G.tail (e j) = G.head (e j) from congrArg Subtype.val eq)] at h
      exact h
    rename_i ne
    rw [ite_eq_right (show G.tail (e j) ≠ G.head (e j) from fun h ↦ ne (Subtype.ext h))] at h
    exact h
  have ends (j) (u : V) (hu : (v u : Sphere) ∈ L.edge (e j)) : u = a j ∨ u = b j := by
    rw [vert] at hu
    exact (L.vertices _ _ hu).imp (fun p ↦ Subtype.ext p) (fun p ↦ Subtype.ext p)
  have meet (j k : X) (ne : j ≠ k) :
      L.edge (e j) ∩ L.edge (e k) ⊆ range (fun u ↦ (v u : Sphere)) := by
    intro z hz
    obtain ⟨u,rfl⟩ := L.intersections _ _ (e.injective.ne ne) hz
    exact ⟨⟨u,within j hz.1⟩,base u⟩
  obtain ⟨P,draw,eq,im⟩ := DrawingFacts.draw a b v iv (L.edge ∘ e) (fun j ↦ by
    have h := sh j
    split_ifs at h ⊢ <;> exact h) ends meet
    (fun j ↦ ⟨_,poly.2 (e j),Subset.rfl⟩)
  rw [show (fun u ↦ (v u : Sphere)) = (fun u : V ↦ L.atV u) from funext vert] at im
  have image : liftPlane (locus (drawingParts P) ∪ range v) ⊆ annulus D D' := by
    rw [im]
    exact union_subset (range_subset_iff.mpr fun u ↦ u.property) (iUnion_subset within)
  have sub (j) : outer.v j ∈ V := by
    have h := (DrawingFacts.ring_trace L outer _).mpr (mem_range_self j)
    rw [rim] at h
    exact fun k ↦ k.elim h.2 (fun l ↦ disjoint_left.mp dis
      ((DrawingFacts.cap hd).1.frontier_subset h) (interior_subset l))
  have sub' (j) : inner.v j ∈ V := by
    have h := (DrawingFacts.ring_trace L inner _).mpr (mem_range_self j)
    rw [rim'] at h
    exact fun k ↦ k.elim (fun l ↦ disjoint_left.mp dis (interior_subset l)
      ((DrawingFacts.cap hd').1.frontier_subset h)) h.2
  let o (j) : V := ⟨outer.v j,sub j⟩
  let i (j) : V := ⟨inner.v j,sub' j⟩
  obtain ⟨Q,cq,rq⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_rimDraw L poly w base outer
  obtain ⟨R,cr,rr⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_rimDraw L poly w base inner
  have m₁ : liftPlane (locus (drawingParts P) ∪ range v) ∩ frontier D ⊆
      range (fun j ↦ (v (o j) : Sphere)) := by
    rw [im,← rim,show (fun j ↦ (v (o j) : Sphere)) = L.atV ∘ outer.v from funext fun j ↦ vert _]
    exact graphicAmalgamAtDeepDiskOrApexGrid_aux_meetCycle L outer V e avoid
  have m₂ : liftPlane (locus (drawingParts P) ∪ range v) ∩ frontier D' ⊆
      range (fun j ↦ (v (i j) : Sphere)) := by
    rw [im,← rim',show (fun j ↦ (v (i j) : Sphere)) = L.atV ∘ inner.v from funext fun j ↦ vert _]
    exact graphicAmalgamAtDeepDiskOrApexGrid_aux_meetCycle L inner V e avoid'
  have walls : ∀ S ∈ Z, ∃ K : Set Sphere, IsClosed K ∧ Disjoint D K ∧ D' ⊆ interior K ∧
      frontier K ⊆ liftPlane (locus (drawingParts P) ∪ range v) ∧
      ∀ j ∉ S, liftPlane (locus (P j).parts) ∩ frontier K ⊆ range (fun u ↦ (v u : Sphere)) := by
    intro S hS
    obtain ⟨K,cl,no,into,cover⟩ := bar S hS
    refine ⟨K,cl,no,into,?_,?_⟩
    · rw [im]
      exact cover.trans (iUnion₂_subset fun j _ ↦ (subset_iUnion (L.edge ∘ e) j).trans subset_union_right)
    intro j out z hz
    rw [eq] at hz
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp (cover hz.2)
    exact meet j k (fun h ↦ out (h.symm ▸ hk)) ⟨hz.1,hk'⟩
  obtain ⟨J,fin,c,d,q,atlas,seams⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_augmented a b o i draw cq cr D D' hd hd' dis
    (rq.trans rim) (rr.trans rim') image m₁ m₂ Z walls
  exact ⟨J,fin,c,d,q,graphicAmalgamAtDeepDiskOrApexGrid_aux_include ι atlas,seams⟩

end

section

open Set

variable (L : Drawing G)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_body (e : E) :
    ∃ S ⊆ L.edge e, IsPreconnected S ∧ Disjoint S (range L.atV) ∧ L.edge e ⊆ closure S := by
  have shape := L.shape e
  split at shape
  · rename_i eq
    obtain ⟨f,c,inj,x,_,image⟩ := DrawingFacts.loop shape.1 shape.2
    refine ⟨f '' Ioo 0 2,image.symm ▸ image_mono Ioo_subset_Icc_self,
      isPreconnected_Ioo.image _ c.continuousOn,disjoint_left.mpr ?_,?_⟩
    · rintro z ⟨t,ht,rfl⟩ ⟨u,hu⟩
      have here : L.atV u ∈ L.edge e := hu.symm ▸ image ▸ mem_image_of_mem f (Ioo_subset_Icc_self ht)
      have same : u = G.tail e := (L.vertices e u here).elim id (fun h ↦ h.trans eq.symm)
      exact ht.1.ne' (inj ⟨ht.1.le,ht.2⟩ (by simp) (hu.symm.trans ((congrArg L.atV same).trans x.symm)))
    rw [← image,← closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)]
    exact image_closure_subset_closure_image c
  obtain ⟨f,c,inj,x,y,image⟩ := DrawingFacts.param shape
  refine ⟨f '' Ioo 0 1,image.symm ▸ image_mono Ioo_subset_Icc_self,
    isPreconnected_Ioo.image _ c.continuousOn,disjoint_left.mpr ?_,?_⟩
  · rintro z ⟨t,ht,rfl⟩ ⟨u,hu⟩
    have here : L.atV u ∈ L.edge e := hu.symm ▸ image ▸ mem_image_of_mem f (Ioo_subset_Icc_self ht)
    rcases L.vertices e u here with rfl|rfl
    · exact ht.1.ne' (inj (Ioo_subset_Icc_self ht) (by simp) (hu.symm.trans x.symm))
    exact ht.2.ne (inj (Ioo_subset_Icc_self ht) (by simp) (hu.symm.trans y.symm))
  rw [← image,← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact image_closure_subset_closure_image c

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_edgeSide (C : Cycle G) {D : Set Sphere}
    (disk : ClosedDisk D) (fr : C.trace L = frontier D) (e : E) :
    L.edge e ⊆ D ∨ Disjoint (L.edge e) (interior D) := by
  by_cases rim : e ∈ range C.e
  · obtain ⟨j,rfl⟩ := rim
    left
    intro z hz
    apply (DrawingFacts.cap disk).1.frontier_subset
    rw [← fr]
    exact mem_iUnion.mpr ⟨j,hz⟩
  obtain ⟨S,sub,pre,free,dense⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_body L e
  have avoid : Disjoint S (frontier D) := by
    rw [← fr]
    refine disjoint_left.mpr ?_
    rintro z hz meet
    obtain ⟨j,hj⟩ := mem_iUnion.mp meet
    exact disjoint_left.mp free hz (L.intersections _ _ (fun h ↦ rim ⟨j,h.symm⟩) ⟨sub hz,hj⟩)
  rcases graphicAmalgamAtDeepDiskOrApexGrid_aux_sides (DrawingFacts.cap disk).1 pre avoid with h|h
  · exact .inl (dense.trans (closure_minimal (h.trans interior_subset) (DrawingFacts.cap disk).1))
  right
  refine disjoint_left.mpr fun z hz hi ↦ ?_
  rw [interior_eq_compl_closure_compl] at hi
  exact hi (closure_mono h (dense hz))

theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_polygonalCycle (poly : L.polygonal) (C : Cycle G) : Polygonal (C.trace L) := by
  choose d hd using poly.2
  refine ⟨Finset.univ.biUnion (fun i ↦ d (C.e i)),?_⟩
  ext w
  simp only [Cycle.trace,hd,Set.mem_iUnion,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,p,hp,h⟩
    exact ⟨p,⟨i,hp⟩,h⟩
  rintro ⟨p,⟨i,hi⟩,h⟩
  exact ⟨i,p,hi,h⟩

end

section

open Set

private structure graphicAmalgamAtDeepDiskOrApexGrid_aux_nest (L : Drawing G) (rim : Cycle G)
    (C : Fin (n+1) → Cycle G) (D : Fin (n+1) → Set Sphere) where
  O : Set Sphere
  poly : L.polygonal
  outer : ClosedDisk O
  edge : ∀ e, Disjoint (L.edge e) (interior O)
  border : rim.trace L = frontier O
  disks : ∀ j, ClosedDisk (D j)
  curves : ∀ j, (C j).trace L = frontier (D j)
  off : ∀ j, Disjoint O (D j)
  nested : ∀ j k, j < k → D j ⊆ interior (D k)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_prepare (L : Drawing G) (A : Set Sphere) (rim : Cycle G)
    (C : Fin (n+1) → Cycle G) (D : Fin (n+1) → Set Sphere)
    (cycles : diskCycles L A rim C D) : Nonempty (graphicAmalgamAtDeepDiskOrApexGrid_aux_nest L rim C D) := by
  obtain ⟨da,poly,draw,front,_,disks,steps⟩ := cycles
  obtain ⟨closed,curve,polygonal,side⟩ := DrawingFacts.cap da
  obtain ⟨T,ht,ne,_⟩ := DrawingFacts.other curve side
  have ext : ClosedDisk (closure T) := ⟨_,_,curve,polygonal,ht,rfl⟩
  obtain ⟨intT,frT,_⟩ := DrawingFacts.jordan curve ht
  have outside : Disjoint A T := by
    refine disjoint_left.mpr ?_
    intro z hz h
    have ih : z ∈ interior A := by
      by_contra miss
      exact (DrawingFacts.component ht).1 h ((mem_frontier_iff_notMem_interior hz).mpr miss)
    exact ne (DrawingFacts.ring_same ht side h ih)
  have inside (j) : (C j).trace L ⊆ interior A := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    have mem : z ∈ A := draw (.inr (mem_iUnion.mpr ⟨_,hk⟩))
    by_contra out
    have hit : z ∈ rim.trace L := front.symm ▸ (mem_frontier_iff_notMem_interior mem).mpr out
    obtain ⟨u,hu⟩ := mem_iUnion.mp hit
    have neq : (C j).e k ≠ rim.e u := by
      intro eq
      have h := (DrawingFacts.ring_contains L ((C j).e k)).1
      apply disjoint_left.mp (disks j).2.1 ((DrawingFacts.ring_trace L (C j) _).mp (mem_iUnion.mpr ⟨k,h⟩))
      exact (DrawingFacts.ring_trace L rim _).mp (mem_iUnion.mpr ⟨u,by rw [← eq]; exact h⟩)
    obtain ⟨v,rfl⟩ := L.intersections _ _ neq ⟨hk,hu⟩
    exact disjoint_left.mp (disks j).2.1 ((DrawingFacts.ring_trace L _ _).mp hz)
      ((DrawingFacts.ring_trace L _ _).mp hit)
  have data (j) : ClosedDisk (D j) ∧ (C j).trace L = frontier (D j) ∧ D j ⊆ interior A := by
    obtain ⟨_,_,S,hs,off,eq⟩ := disks j
    have hc := DrawingFacts.ring_curve L (C j)
    rw [eq]
    refine ⟨⟨_,_,hc,graphicAmalgamAtDeepDiskOrApexGrid_aux_polygonalCycle L poly _,hs,rfl⟩,(DrawingFacts.jordan hc hs).2.1.symm,?_⟩
    have dis : Disjoint (closure S) (frontier A) := by
      rw [DrawingFacts.componentClosure hc hs]
      exact disjoint_union_left.mpr ⟨off,disjoint_left.mpr fun _ h k ↦ k.2 (inside j h)⟩
    apply (graphicAmalgamAtDeepDiskOrApexGrid_aux_sides closed (DrawingFacts.component hs).2.isPreconnected.closure dis).resolve_right
    intro out
    have h := (DrawingFacts.ring_trace L (C j) _).mpr (mem_range_self 0)
    rw [DrawingFacts.componentClosure hc hs] at out
    exact out (.inr h) (interior_subset (inside j h))
  have monotone : Monotone D :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ (steps i).trans interior_subset
  refine ⟨closure T,poly,ext,?_,front.trans frT.symm,fun j ↦ (data j).1,
    fun j ↦ (data j).2.1,?_,?_⟩
  · intro e
    rw [intT]
    exact outside.mono_left (fun z hz ↦ draw (.inr (mem_iUnion.mpr ⟨e,hz⟩)))
  · intro j
    rw [DrawingFacts.componentClosure curve ht]
    exact disjoint_union_left.mpr ⟨outside.symm.mono_right ((data j).2.2.trans interior_subset),
      disjoint_left.mpr fun _ h k ↦ h.2 ((data j).2.2 k)⟩
  intro j k lt
  let i : Fin n := ⟨k.val-1,by omega⟩
  have eq : i.succ = k := Fin.ext (by simp only [i,Fin.val_succ]; omega)
  exact (monotone (show j ≤ i.castSucc by simp only [Fin.le_def,i,Fin.val_castSucc]; omega)).trans
    (by rw [← eq]; exact steps i)

end

section

open Set Shared

variable {L : Drawing G} {rim : Cycle G} {C : Fin (n+1) → Cycle G}
    {D : Fin (n+1) → Set Sphere} (A : graphicAmalgamAtDeepDiskOrApexGrid_aux_nest L rim C D)

private def graphicAmalgamAtDeepDiskOrApexGrid_aux_depths (L : Drawing G) (rim : Cycle G)
    (D : Fin (n+1) → Set Sphere) (f : U → ℕ) :=
  (∀ x, f x ≤ 2*n+1) ∧ (∀ j, f (rim.v j) = 0) ∧
  ∀ x (k : Fin (n+1)), 0 < k.val →
    (f x < 2*(n+1-k.val) ↔ L.atV x ∉ D k) ∧
    (2*(n+1-k.val) < f x ↔ L.atV x ∈ interior (D k))

-- Even heights label cycles, odd heights label the regions between cycles.
include A in
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_depth : ∃ f, graphicAmalgamAtDeepDiskOrApexGrid_aux_depths L rim D f := by
  have get (x : U) : ∃ h : ℕ, h ≤ 2*n+1 ∧ (x ∈ range rim.v → h = 0) ∧
      ∀ k : Fin (n+1), 0 < k.val →
        (h < 2*(n+1-k.val) ↔ L.atV x ∉ D k) ∧
        (2*(n+1-k.val) < h ↔ L.atV x ∈ interior (D k)) := by
    let J := {k : Fin (n+1) | 0 < k.val ∧ L.atV x ∈ D k}
    by_cases empty : J.Nonempty
    · obtain ⟨j,⟨pos,mem⟩,least⟩ := Set.exists_min_image J Fin.val J.toFinite empty
      let h := 2*(n+1-j.val) + if L.atV x ∈ interior (D j) then 1 else 0
      refine ⟨h,by unfold h; split <;> omega,?_,?_⟩
      · intro inrim
        have hit := (DrawingFacts.ring_trace L rim _).mpr inrim
        rw [A.border] at hit
        exact (disjoint_left.mp (A.off j) ((DrawingFacts.cap A.outer).1.frontier_subset hit) mem).elim
      intro k hk
      rcases lt_trichotomy k j with lt|rfl|gt
      · have outside : L.atV x ∉ D k := fun hit ↦ (Fin.lt_def.mp lt).not_ge (least k ⟨hk,hit⟩)
        have out : L.atV x ∉ interior (D k) := fun g ↦ outside (interior_subset g)
        exact ⟨iff_of_true (by unfold h; split <;> omega) outside,
          iff_of_false (by unfold h; split <;> omega) out⟩
      · unfold h
        split
        · rename_i hi
          exact ⟨iff_of_false (by omega) (not_not.mpr mem),iff_of_true (by omega) hi⟩
        rename_i hi
        exact ⟨iff_of_false (by omega) (not_not.mpr mem),iff_of_false (by omega) hi⟩
      have inside := A.nested j k gt mem
      have full := interior_subset inside
      exact ⟨iff_of_false (by unfold h; split <;> omega) (not_not.mpr full),
        iff_of_true (by unfold h; split <;> omega) inside⟩
    refine ⟨0,Nat.zero_le _,fun _ ↦ rfl,?_⟩
    intro k hk
    have out : L.atV x ∉ D k := fun hx ↦ empty ⟨k,hk,hx⟩
    have hi : L.atV x ∉ interior (D k) := fun g ↦ out (interior_subset g)
    exact ⟨iff_of_true (by omega) out,iff_of_false (by omega) hi⟩
  choose f bound zero profile using get
  exact ⟨f,bound,fun j ↦ zero _ (mem_range_self j),profile⟩

variable {f : U → ℕ} (dep : graphicAmalgamAtDeepDiskOrApexGrid_aux_depths L rim D f)

include A dep in
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_level (k : Fin (n+1)) (pos : 0 < k.val) :
    range (C k).v = Rings.ring f (n+1-k.val) := by
  ext x
  obtain ⟨lo,hi⟩ := dep.2.2 x k pos
  rw [← DrawingFacts.ring_trace L,A.curves]
  change _ ↔ f x = 2*(n+1-k.val)
  rw [frontier,(DrawingFacts.cap (A.disks k)).1.closure_eq]
  change (L.atV x ∈ D k ∧ L.atV x ∉ interior (D k)) ↔ _
  grind

include A dep in
private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_graded (e : E) : Rings.step f (G.tail e) (G.head e) := by
  intro i
  have a := dep.1 (G.tail e)
  have b := dep.1 (G.head e)
  by_cases size : 1 ≤ i ∧ i ≤ n
  · let k : Fin (n+1) := ⟨n+1-i,by omega⟩
    have kpos : 0 < k.val := by simp only [k]; omega
    have eq : n+1-k.val = i := by simp only [k]; omega
    obtain ⟨ax,ay⟩ := dep.2.2 (G.tail e) k kpos
    obtain ⟨bx,by'⟩ := dep.2.2 (G.head e) k kpos
    rw [eq] at ax ay bx by'
    obtain ⟨l,r⟩ := DrawingFacts.ring_contains L e
    rcases graphicAmalgamAtDeepDiskOrApexGrid_aux_edgeSide L (C k) (A.disks k) (A.curves k) e with h|h
    · exact ⟨fun lt ↦ (ax.mp lt (h l)).elim,fun lt ↦ (bx.mp lt (h r)).elim⟩
    exact ⟨fun _ ↦ le_of_not_gt fun lt ↦ disjoint_left.mp h r (by'.mp lt),
      fun _ ↦ le_of_not_gt fun lt ↦ disjoint_left.mp h l (ay.mp lt)⟩
  omega

end

section

open Set Shared

private structure graphicAmalgamAtDeepDiskOrApexGrid_aux_diskData {X : Type} (L : Drawing G) (rim : Cycle G)
    (C : Fin (n+1) → Cycle G) (D : Fin (n+1) → Set Sphere)
    (H : Scenery.Scene X U) (i : E ↪ X) (S : Set X) extends nest : graphicAmalgamAtDeepDiskOrApexGrid_aux_nest L rim C D where
  graph : H.graph = i '' (range rim.e)ᶜ
  roots : H.rim = range rim.v
  ends : ∀ e ∉ range rim.e, H.a (i e) = G.tail e ∧ H.b (i e) = G.head e
  shore : S = i '' {e | L.edge e ⊆ D 0}

variable {L : Drawing G} {rim : Cycle G} {C : Fin (n+1) → Cycle G}
    {D : Fin (n+1) → Set Sphere} {X : Type} {H : Scenery.Scene X U} {i : E ↪ X}
    {S : Set X} (A : graphicAmalgamAtDeepDiskOrApexGrid_aux_diskData L rim C D H i S)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_rimEdge (L : Drawing G) (rim : Cycle G) (e) (he : e ∈ range rim.e) :
    L.edge e ⊆ rim.trace L := by
  obtain ⟨j,rfl⟩ := he
  exact subset_iUnion (fun k ↦ L.edge (rim.e k)) j

include A

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_away (e) (k) (inside : L.edge e ⊆ D k) : e ∉ range rim.e := by
  intro hit
  have fr := graphicAmalgamAtDeepDiskOrApexGrid_aux_rimEdge L rim e hit (DrawingFacts.ring_contains L e).1
  rw [A.border] at fr
  exact disjoint_left.mp (A.off k) ((DrawingFacts.cap A.outer).1.frontier_subset fr)
    (inside (DrawingFacts.ring_contains L e).1)

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_inc (k) (e) (he : e ∈ range (C k).e) : L.edge e ⊆ D k := by
  have eq := graphicAmalgamAtDeepDiskOrApexGrid_aux_rimEdge L _ e he
  rw [A.curves] at eq
  exact eq.trans (DrawingFacts.cap (A.disks k)).1.frontier_subset

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_real (e) (he : e ∈ H.graph) :
    ∃ u, i u = e ∧ u ∉ range rim.e ∧ H.a e = G.tail u ∧ H.b e = G.head u := by
  rw [A.graph] at he
  obtain ⟨u,hu,rfl⟩ := he
  exact ⟨u,rfl,hu,A.ends _ hu⟩

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_outside (e) (he : e ∈ H.graph \ S) :
    ∃ u, i u = e ∧ u ∉ range rim.e ∧ H.a e = G.tail u ∧ H.b e = G.head u ∧
      Disjoint (L.edge u) (interior (D 0)) ∧ u ∉ range (C 0).e := by
  obtain ⟨u,rfl,hr,a,b⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_real A e he.1
  have no : ¬ L.edge u ⊆ D 0 := fun h ↦ he.2 (A.shore.symm ▸ mem_image_of_mem i h)
  exact ⟨u,rfl,hr,a,b,(graphicAmalgamAtDeepDiskOrApexGrid_aux_edgeSide L (C 0) (A.disks 0) (A.curves 0) u).resolve_left no,
    fun h ↦ no (graphicAmalgamAtDeepDiskOrApexGrid_aux_inc A _ _ h)⟩

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_divide : Scenery.Divide H S (C 0).v {x | L.atV x ∉ D 0} := by
  have away (x) (h : L.atV x ∉ interior (D 0)) :
      x ∈ {x | L.atV x ∉ D 0} ∪ range (C 0).v := by
    by_cases k : L.atV x ∈ D 0
    · right
      rw [← DrawingFacts.ring_trace L,A.curves]
      exact (mem_frontier_iff_notMem_interior k).mpr h
    exact .inl k
  refine ⟨?_,(C 0).v.injective,?_,?_,?_,?_⟩
  · rw [A.shore,A.graph]
    exact image_mono (fun e h ↦ graphicAmalgamAtDeepDiskOrApexGrid_aux_away A e 0 h)
  · intro j h
    have fr := (DrawingFacts.ring_trace L (C 0) _).mpr (mem_range_self j)
    rw [A.curves] at fr
    exact h ((DrawingFacts.cap (A.disks 0)).1.frontier_subset fr)
  · rw [A.roots]
    intro x hx
    have fr := (DrawingFacts.ring_trace L rim _).mpr hx
    rw [A.border] at fr
    exact .inl (disjoint_left.mp (A.off 0) ((DrawingFacts.cap A.outer).1.frontier_subset fr))
  · rw [A.shore]
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨a,b⟩ := A.ends e (graphicAmalgamAtDeepDiskOrApexGrid_aux_away A e 0 he)
    rw [a,b]
    exact ⟨fun h ↦ h (he (DrawingFacts.ring_contains L e).1),fun h ↦ h (he (DrawingFacts.ring_contains L e).2)⟩
  intro e he
  obtain ⟨u,_,_,a,b,out,_⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_outside A _ he
  rw [a,b]
  exact ⟨away _ (disjoint_left.mp out (DrawingFacts.ring_contains L u).1),
    away _ (disjoint_left.mp out (DrawingFacts.ring_contains L u).2)⟩

end

section

open Set Shared

variable {L : Drawing G} {rim : Cycle G} {C : Fin (n+1) → Cycle G}
    {D : Fin (n+1) → Set Sphere} {X : Type} {H : Scenery.Scene X U} {i : E ↪ X}
    {S : Set X} (A : graphicAmalgamAtDeepDiskOrApexGrid_aux_diskData L rim C D H i S)

include A

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_join {e : E} {x y : U} (he : i e ∈ S)
    (join : G.joins e x y) : WallGraph.Adj H.a H.b S x y := by
  have h := (graphicAmalgamAtDeepDiskOrApexGrid_aux_divide A).edges he
  rw [A.graph,i.injective.mem_set_image] at h
  obtain ⟨a,b⟩ := A.ends e h
  refine ⟨i e,he,?_⟩
  unfold Interior.join
  rw [a,b]
  exact join

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_order : PairRepair.DiskOrder H.a H.b S (C 0).v := by
  let T := {e | L.edge e ⊆ D 0}
  let B : Graph U T := ⟨G.tail ∘ Subtype.val,G.head ∘ Subtype.val⟩
  let M : Drawing B := {
    atV := L.atV
    edge := L.edge ∘ Subtype.val
    shape := fun e ↦ L.shape _
    vertices := fun e ↦ L.vertices _
    intersections := fun e d ne ↦ L.intersections _ _ (Subtype.val_injective.ne ne) }
  let cycle : Fin ((C 0).last+1) ↪ T :=
    ⟨fun j ↦ ⟨_,graphicAmalgamAtDeepDiskOrApexGrid_aux_inc A 0 _ (mem_range_self j)⟩,
      fun _ _ h ↦ (C 0).e.injective (congrArg Subtype.val h)⟩
  constructor
  · intro j
    apply graphicAmalgamAtDeepDiskOrApexGrid_aux_join A _ ((C 0).joins j)
    rw [A.shore]
    exact mem_image_of_mem _ (cycle j).property
  have tied (W) (h : WallGraph.Tied H.a H.b S W) : WallGraph.Tied B.tail B.head univ W := by
    intro w step
    apply h w
    rintro x hx y hy ⟨e,he,j⟩
    rw [A.shore] at he
    obtain ⟨u,hu,rfl⟩ := he
    obtain ⟨a,b⟩ := A.ends _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_away A u 0 hu)
    unfold Interior.join at j
    rw [a,b] at j
    exact step _ hx _ hy ⟨⟨u,hu⟩,trivial,j⟩
  intro W Y hw hy dis j k l r jk kl lr inW inY w' y'
  exact DrawingFacts.avoid M (C 0).v (C 0).v.injective
    ⟨A.poly.1,fun e ↦ A.poly.2 e.val⟩ (D 0) cycle (A.disks 0) (fun e ↦ e.property)
    (C 0).joins (A.curves 0) W Y (tied W hw) (tied Y hy) dis j k l r jk kl lr inW inY w' y'

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_beltEdge {k : Fin (n+1)} (pos : 0 < k.val) (j) :
    i ((C k).e j) ∈ H.graph \ S := by
  let e := (C k).e j
  have sub : L.edge e ⊆ D k := graphicAmalgamAtDeepDiskOrApexGrid_aux_inc A k _ (mem_range_self j)
  rw [A.graph,A.shore]
  refine ⟨mem_image_of_mem i (graphicAmalgamAtDeepDiskOrApexGrid_aux_away A _ k sub),?_⟩
  intro h
  have inD : L.edge e ⊆ D 0 := i.injective.mem_set_image.mp h
  have fr : L.atV (G.tail e) ∈ frontier (D k) := by
    rw [← A.curves]
    exact mem_iUnion.mpr ⟨j,(DrawingFacts.ring_contains L e).1⟩
  exact fr.2 (A.nested 0 k pos (inD (DrawingFacts.ring_contains L e).1))

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_beltTied {k : Fin (n+1)} (pos : 0 < k.val) :
    WallGraph.Tied H.a H.b (H.graph \ S) (range (C k).v) := by
  intro w step
  have same (j : Fin ((C k).last+1)) : w ((C k).v j) = w ((C k).v 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans (Eq.symm (step _ (mem_range_self j.castSucc) _ (mem_range_self j.succ) ?_)) ih
      have h := graphicAmalgamAtDeepDiskOrApexGrid_aux_beltEdge A pos j.castSucc
      refine ⟨_,h,?_⟩
      obtain ⟨e,he⟩ := A.ends _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_away A _ k (graphicAmalgamAtDeepDiskOrApexGrid_aux_inc A _ _ (mem_range_self j.castSucc)))
      unfold Interior.join
      rw [e,he]
      have adj := (C k).joins j.castSucc
      rw [show next _ j.castSucc = j.succ by simp [next]] at adj
      exact adj
  rintro _ ⟨j,rfl⟩ _ ⟨l,rfl⟩
  exact (same j).trans (same l).symm

end

section

open Set Shared

variable {L : Drawing G} {rim : Cycle G} {C : Fin (n+1) → Cycle G}
    {D : Fin (n+1) → Set Sphere} {X : Type} {H : Scenery.Scene X U} {i : E ↪ X}
    {S : Set X} (A : graphicAmalgamAtDeepDiskOrApexGrid_aux_diskData L rim C D H i S)

include A

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_bandData [Fintype U] [Fintype X] (k : Fin (n+1)) (Y : Set X)
    (sub : Y ⊆ H.graph \ S) (Z : Set (Set X))
    (out : ∀ e, i e ∈ Y → Disjoint (L.edge e) (interior (D k)) ∧ e ∉ range (C k).e)
    (bars : ∀ W ∈ Z, ∃ j, k < j ∧ ∀ l, i ((C j).e l) ∈ Y ∩ W) :
    Surface.Band H.a H.b Y rim.v (C k).v Z := by
  apply graphicAmalgamAtDeepDiskOrApexGrid_aux_unrestrict
  choose e atE avoid a b rest using fun x : Y ↦ graphicAmalgamAtDeepDiskOrApexGrid_aux_outside A x (sub x.property)
  let u : Y ↪ E := ⟨e,fun x y h ↦ Subtype.ext
    ((atE x).symm.trans ((congrArg i h).trans (atE y)))⟩
  have outer (x : Y) := out (e x) ((atE x).symm ▸ x.property)
  refine graphicAmalgamAtDeepDiskOrApexGrid_aux_surface _ _ L A.poly A.O (D k) rim (C k) A.outer (A.disks k)
    A.border (A.curves k) (A.off k) u (funext a) (funext b) ?_ avoid
    (fun x ↦ (outer x).2) _ ?_
  · intro x z hz h
    exact h.elim (disjoint_left.mp (A.edge _) hz) (disjoint_left.mp (outer x).1 hz)
  rintro _ ⟨W,hW,rfl⟩
  obtain ⟨j,lt,onBelt⟩ := bars W hW
  refine ⟨D j,(DrawingFacts.cap (A.disks j)).1,A.off j,A.nested _ _ lt,?_⟩
  rw [← A.curves]
  intro z hz
  obtain ⟨l,hl⟩ := mem_iUnion.mp hz
  let x : Y := ⟨_,(onBelt l).1⟩
  have eq : u x = (C j).e l := i.injective (atE x)
  exact mem_iUnion₂.mpr ⟨x,(onBelt l).2,eq.symm ▸ hl⟩

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_annular [Fintype U] [Fintype X] :
    Surface.Band H.a H.b (H.graph \ S) rim.v (C 0).v ∅ := by
  refine graphicAmalgamAtDeepDiskOrApexGrid_aux_bandData A _ _ Subset.rfl _ ?_ (by simp)
  intro e he
  obtain ⟨u,eq,_,_,_,side,off⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_outside A _ he
  exact i.injective eq ▸ And.intro side off

variable {f : U → ℕ} (dep : graphicAmalgamAtDeepDiskOrApexGrid_aux_depths L rim D f)

include dep

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_wall [Fintype U] [Fintype X] {j s : ℕ} (pos : 1 ≤ s) (le : s ≤ j)
    (size : j ≤ n) :
    ∃ (k : ℕ) (y : Fin (k+1) → U), range y = Rings.ring f j ∧
      Surface.Band H.a H.b (Rings.outerEdges H.a H.b (H.graph \ S) f j) rim.v y
        (Rings.seams H.a H.b (H.graph \ S) f s j) := by
  let k : Fin (n+1) := ⟨n+1-j,by omega⟩
  have kp : 0 < k.val := by simp only [k]; omega
  have kj : n+1-k.val = j := by simp only [k]; omega
  have set := graphicAmalgamAtDeepDiskOrApexGrid_aux_level A.nest dep k kp
  rw [kj] at set
  refine ⟨_,(C k).v,set,graphicAmalgamAtDeepDiskOrApexGrid_aux_bandData A k (Rings.outerEdges H.a H.b (H.graph \ S) f j)
    (fun _ h ↦ h.1) _ ?_ ?_⟩
  · intro e he
    obtain ⟨u,eq,hr,_,_,_⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_outside A _ he.1
    obtain rfl := i.injective eq
    have notin : ¬L.edge u ⊆ D k := by
      intro sub
      obtain ⟨a,b⟩ := A.ends _ hr
      have h := he.2
      rw [a,b,← kj] at h
      exact h.elim (fun l ↦ (dep.2.2 _ k kp).1.mp l (sub (DrawingFacts.ring_contains L u).1))
        (fun l ↦ (dep.2.2 _ k kp).1.mp l (sub (DrawingFacts.ring_contains L u).2))
    exact ⟨(graphicAmalgamAtDeepDiskOrApexGrid_aux_edgeSide L _ (A.disks k) (A.curves k) u).resolve_left notin,
      fun h ↦ notin (graphicAmalgamAtDeepDiskOrApexGrid_aux_inc A k _ h)⟩
  rintro _ ⟨t,st,tj,rfl⟩
  let r : Fin (n+1) := ⟨n+1-t,by omega⟩
  have rp : 0 < r.val := by simp only [r]; omega
  have rt : n+1-r.val = t := by simp only [r]; omega
  have eq := graphicAmalgamAtDeepDiskOrApexGrid_aux_level A.nest dep r rp
  rw [rt] at eq
  refine ⟨r,by omega,?_⟩
  intro l
  have cut := graphicAmalgamAtDeepDiskOrApexGrid_aux_beltEdge A rp l
  have sub := graphicAmalgamAtDeepDiskOrApexGrid_aux_inc A r _ (mem_range_self l)
  obtain ⟨a,b⟩ := A.ends _ (graphicAmalgamAtDeepDiskOrApexGrid_aux_away A _ _ sub)
  have ends : H.a (i ((C r).e l)) ∈ Rings.ring f t ∧
      H.b (i ((C r).e l)) ∈ Rings.ring f t := by
    rw [← eq,a,b]
    rcases (C r).joins l with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> exact ⟨mem_range_self _,mem_range_self _⟩
  have ht : f (H.a (i ((C r).e l))) = 2*t := ends.1
  exact ⟨⟨cut,.inl (by omega)⟩,cut,ends⟩

end

section

open Set Shared

variable {L : Drawing G} {rim : Cycle G} {C : Fin (n+1) → Cycle G}
    {D : Fin (n+1) → Set Sphere} {X : Type} {H : Scenery.Scene X U} {i : E ↪ X}
    {S : Set X} (A : graphicAmalgamAtDeepDiskOrApexGrid_aux_diskData L rim C D H i S)

include A

private theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_placed [Fintype U] [Fintype X] {N : ℕ} (size : 2*N+1 ≤ n) :
    Rings.Placed (Scenery.total H) S N := by
  let nest := A.nest
  obtain ⟨f,dep⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_depth nest
  have ring (j : ℕ) (pos : 0 < j) (small : j ≤ n) :
      (Rings.ring f j).Nonempty ∧ WallGraph.Tied H.a H.b (H.graph \ S) (Rings.ring f j) := by
    let k : Fin (n+1) := ⟨n+1-j,by omega⟩
    have kp : 0 < k.val := by simp only [k]; omega
    have eq := graphicAmalgamAtDeepDiskOrApexGrid_aux_level nest dep k kp
    rw [show n+1-k.val = j by simp only [k]; omega] at eq
    rw [← eq]
    exact ⟨range_nonempty _,graphicAmalgamAtDeepDiskOrApexGrid_aux_beltTied A kp⟩
  refine ⟨U,inferInstance,rim.last,(C 0).last,N+1,n,H,(C 0).v,rim.v,{x | L.atV x ∉ D 0},f,
    rfl,graphicAmalgamAtDeepDiskOrApexGrid_aux_divide A,graphicAmalgamAtDeepDiskOrApexGrid_aux_order A,?_,by omega,by omega⟩
  refine ⟨A.roots.subset,fun j hj h ↦ ring j hj (by omega),
    ⟨?_,rim.v.injective,dep.2.1,?_,graphicAmalgamAtDeepDiskOrApexGrid_aux_annular A,
      fun j hj h ↦ (ring j (by omega) h).2,fun j hj h ↦ graphicAmalgamAtDeepDiskOrApexGrid_aux_wall A dep (by omega) hj h⟩⟩
  · intro e he
    obtain ⟨u,_,_,a,b⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_real A _ he.1
    rw [a,b]
    exact graphicAmalgamAtDeepDiskOrApexGrid_aux_graded nest dep u
  intro j
  let k : Fin (n+1) := ⟨1,by omega⟩
  have fr := (DrawingFacts.ring_trace L (C 0) _).mpr (mem_range_self j)
  rw [A.curves] at fr
  have hit := A.nested 0 k (by exact Nat.zero_lt_one) ((DrawingFacts.cap (A.disks 0)).1.frontier_subset fr)
  have deep := (dep.2.2 _ k Nat.zero_lt_one).2.mpr hit
  simpa [k] using deep

end

section

open Set Shared

theorem graphicAmalgamAtDeepDiskOrApexGrid_aux_disk {X : Type} [Fintype X] {V : BinarySpace X} {S : Set X}
    (disk : DeepDisk V S n) {N : ℕ} (size : 2*N+1 ≤ n) : Rings.Placed V S N := by
  obtain ⟨_,U,E,F,fu,fe,_,G,L,A,rim,C,D,label,_,cycles,inside,extra⟩ := disk
  obtain ⟨nest⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_prepare L A rim C D cycles
  let i : E ↪ X := ⟨fun e ↦ label (.inl e),label.injective.comp Sum.inl_injective⟩
  let _ : Nonempty U := ⟨rim.v 0⟩
  have rest (e) (off : e ∉ (range rim.e)ᶜ) : G.tail e ∈ range rim.v ∧ G.head e ∈ range rim.v := by
    have h := graphicAmalgamAtDeepDiskOrApexGrid_aux_rimEdge L rim e (not_not.mp off)
    exact ⟨(DrawingFacts.ring_trace L _ _).mp (h (DrawingFacts.ring_contains L _).1),
      (DrawingFacts.ring_trace L _ _).mp (h (DrawingFacts.ring_contains L _).2)⟩
  obtain ⟨H,eq,graph,roots,ends⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_scene V G _ label extra _ rest
  let data : graphicAmalgamAtDeepDiskOrApexGrid_aux_diskData L rim C D H i S := ⟨nest,graph,roots,ends,inside⟩
  exact eq ▸ graphicAmalgamAtDeepDiskOrApexGrid_aux_placed data size

end
end GroupOptimization.DeltaModularIP.Disk
end

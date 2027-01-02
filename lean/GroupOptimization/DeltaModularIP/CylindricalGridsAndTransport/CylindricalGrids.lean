import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.CylindricalGridsHelpers
import GroupOptimization.DeltaModularIP.MarkedClusters
import GroupOptimization.DeltaModularIP.Shared.Angular.Atlas
import GroupOptimization.DeltaModularIP.Shared.Cylinder.Layer

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

open private longVectors_aux_limit from GroupOptimization.DeltaModularIP.GraphicReadouts

section

open Shared

private theorem cylindricalGrids_aux_compose {X Y : Type} {a b : E → U} {l r : I → X} {s t : J → Y}
    {B : X → Set U} {C : Y → Set X}
    (h : WallGraph.Model a b Set.univ l r B) (g : WallGraph.Model l r Set.univ s t C) :
    WallGraph.Model a b Set.univ s t (fun y ↦ ⋃ x ∈ C y, B x) := by
  have within {x y u} (c : x ∈ C y) (d : u ∈ B x) : u ∈ ⋃ x ∈ C y, B x :=
    Set.mem_iUnion₂.mpr ⟨x,c,d⟩
  constructor
  · intro y
    obtain ⟨x,c⟩ := g.live y
    obtain ⟨u,d⟩ := h.live x
    exact ⟨u,within c d⟩
  · intro i j u hi hj
    obtain ⟨x,c,d⟩ := Set.mem_iUnion₂.mp hi
    obtain ⟨z,e,f⟩ := Set.mem_iUnion₂.mp hj
    obtain rfl := h.apart _ _ _ d f
    exact g.apart i j _ c e
  · intro y w along
    choose v hv using h.live
    have flat (x) (cx : x ∈ C y) (u) (hu : u ∈ B x) : w u = w (v x) :=
      h.tied x w (fun _ hx _ hz ↦ along _ (within cx hx) _ (within cx hz)) u hu _ (hv x)
    have same (x) (cx : x ∈ C y) (z) (cz : z ∈ C y)
        (link : WallGraph.Adj l r Set.univ x z) : w (v x) = w (v z) := by
      obtain ⟨e,_,hit⟩ := link
      obtain ⟨u,hu,d,hd,cross⟩ := h.crosses e
      rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (flat _ cx _ hu).symm.trans
          ((along _ (within cx hu) _ (within cz hd) cross).trans (flat _ cz _ hd))
      exact ((flat _ cz _ hu).symm.trans
        ((along _ (within cz hu) _ (within cx hd) cross).trans (flat _ cx _ hd))).symm
    intro u hu z hz
    obtain ⟨i,c,d⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨j,e,f⟩ := Set.mem_iUnion₂.mp hz
    exact (flat i c u d).trans ((g.tied y (w ∘ v) same i c j e).trans (flat j e z f).symm)
  intro j
  obtain ⟨x,hx,z,hz,i,_,hit⟩ := g.crosses j
  obtain ⟨u,hu,v,hv,e,he,link⟩ := h.crosses i
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨u,within hx hu,v,within hz hv,e,he,link⟩
  exact ⟨v,within hx hv,u,within hz hu,e,he,link.symm⟩

private theorem cylindricalGrids_aux_swap {d t : ℕ} {B : Fin (d+1) × Fin (t+1) → Set U}
    (h : Model G (cylinder d t) B) :
    WallGraph.Model G.tail G.head Set.univ Cylinder.origin Cylinder.dest (B ∘ Prod.swap) := by
  obtain ⟨apart,conn,cross⟩ := h
  constructor
  · exact fun i ↦ (conn i.swap).1
  · intro i j x hi hj
    by_contra ne
    have ne' : i.swap ≠ j.swap := fun e ↦ ne (by simpa using congrArg Prod.swap e)
    exact Set.disjoint_left.mp (apart ne') hi hj
  · intro i w along u hu v hv
    obtain ⟨_,_,path⟩ := (conn i.swap).2 u hu v hv
    clear hv
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨x,y,e,_,hit⟩ := step
      exact (ih x).trans (along _ x _ y ⟨e,trivial,hit⟩)
  intro e
  have convert (j) : ∃ u ∈ B ((cylinder d t).tail j), ∃ v ∈ B ((cylinder d t).head j),
      WallGraph.Adj G.tail G.head Set.univ u v := by
    obtain ⟨k,x,y,hx,hy,h⟩ := cross j
    exact ⟨x,hx,y,hy,k,trivial,h⟩
  cases e with
  | inl x => exact convert (.inl x.swap)
  | inr x => exact convert (.inr x.swap)

private theorem cylindricalGrids_aux_fold {d p : ℕ} {B : Fin (d+1) × Fin (p+2) → Set U}
    (h : Model G (cylinder d (p+1)) B) (o : Fin (d+1) → U) (root : ∀ i, o i ∈ B (i,0))
    (J : Rim p ↪o Fin (d+1)) :
    ∃ (q : Fin (d+1) → Rim p) (C : GridPoint (p+1) → Set U),
      Exterior.groups (m := 4*p+3) J q ∧
      WallGraph.Model G.tail G.head Set.univ Interior.left Interior.right C ∧
      ∀ i, o i ∈ C (LinkedTest.boundary (q i)) := by
  obtain ⟨q,g⟩ := Exterior.groupGaps (m := 4*p+3) J
  have middle := cylindricalGrids_aux_compose (cylindricalGrids_aux_swap h) (Cylinder.grouped (p+1) J q g)
  obtain ⟨square,corners⟩ := Cylinder.shellModel p
  refine ⟨q,_,g,cylindricalGrids_aux_compose middle square,?_⟩
  intro i
  apply Set.mem_iUnion₂.mpr
  refine ⟨_,corners (q i),Set.mem_iUnion₂.mpr ?_⟩
  exact ⟨(0,i),⟨rfl,rfl⟩,root i⟩

end

section

open Shared Matrix

-- Pin the internal edges of the branch sets. A surviving edge is read
-- for each grid edge. Distinct grid edges have distinct readings.
private theorem cylindricalGrids_aux_grid {p : ℕ} {B : GridPoint p → Set U}
    (h : WallGraph.Model G.tail G.head Set.univ Interior.left Interior.right B) :
    ∃ (Z : Set E) (f : GridEdge p ↪ E), (∀ e, f e ∉ Z) ∧
      (∀ x, (∀ e ∈ Z, G.gradient (ZMod 2) x e = 0) →
        ∃ y : Bits (GridPoint p), ∀ i, ∀ u ∈ B i, x u = y i) ∧
      (∀ y : Bits (GridPoint p), ∃ x, (∀ e ∈ Z, G.gradient (ZMod 2) x e = 0) ∧
        ∀ i, ∀ u ∈ B i, x u = y i) ∧
      ∀ (x : Bits U) (y : Bits (GridPoint p)), (∀ i, ∀ u ∈ B i, x u = y i) →
        G.gradient (ZMod 2) x ∘ f = differences y := by
  let Z := {e | ∃ i, G.tail e ∈ B i ∧ G.head e ∈ B i}
  have extend (y : Bits (GridPoint p)) : ∃ x, (∀ e ∈ Z, G.gradient (ZMod 2) x e = 0) ∧
      ∀ i, ∀ u ∈ B i, x u = y i := by
    let x := fun u ↦ if hu : ∃ i, u ∈ B i then y hu.choose else 0
    have agree (i) (u) (hu : u ∈ B i) : x u = y i := by
      have w : ∃ i, u ∈ B i := ⟨i,hu⟩
      exact (dite_eq_left w).trans (congrArg y (h.apart _ _ u w.choose_spec hu))
    refine ⟨x,?_,agree⟩
    rintro e ⟨i,l,r⟩
    exact sub_eq_zero.mpr ((agree _ _ r).trans (agree _ _ l).symm)
  have choose (j : GridEdge p) : ∃ e, ∀ (x : Bits U) (y : Bits (GridPoint p)),
      (∀ i, ∀ u ∈ B i, x u = y i) → G.gradient (ZMod 2) x e = differences y j := by
    obtain ⟨u,hu,v,hv,e,_,join⟩ := h.crosses j
    refine ⟨e,fun x y flat ↦ ?_⟩
    rw [boundaryTests_aux_difference]
    change x (G.head e) - x (G.tail e) = Grid.difference p y j
    rw [Grid.GridBasis.value,sub_eq_add_neg,CharTwo.neg_eq]
    change _ = y (Interior.left j) + y (Interior.right j)
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [flat _ _ hu,flat _ _ hv,add_comm]
    rw [flat _ _ hu,flat _ _ hv]
  choose f eval using choose
  have inj : Injective f := by
    intro j k same
    apply Grid.GridBasis.distinguish
    intro y
    obtain ⟨x,_,flat⟩ := extend y
    rw [← boundaryTests_aux_difference]
    exact (eval j x y flat).symm.trans ((congrArg (G.gradient _ x) same).trans (eval k x y flat))
  refine ⟨Z,⟨f,inj⟩,?_,?_,extend,fun x y flat ↦ funext fun e ↦ eval e x y flat⟩
  · intro j hin
    let y : Bits (GridPoint p) := Pi.single (Grid.GridBasis.start j) 1
    obtain ⟨x,hx,flat⟩ := extend y
    have bad : differences y j = 0 := (eval j x y flat).symm.trans (hx _ hin)
    rw [boundaryTests_aux_difference] at bad
    simp [Grid.GridBasis.value,y,(Grid.GridBasis.different j).symm] at bad
  intro x pin
  choose u hu using h.live
  refine ⟨x ∘ u,fun i v hv ↦ h.tied i x ?_ v hv (u i) (hu i)⟩
  rintro s hs t ht ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (sub_eq_zero.mp (pin e ⟨i,hs,ht⟩)).symm
  exact sub_eq_zero.mp (pin e ⟨i,ht,hs⟩)

private theorem cylindricalGrids_aux_table [Fintype F] [Fintype I] {p d : ℕ}
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (d+1)) (ZMod 2))
    (b : I ↪ F) (inv : IsUnit (R.submatrix id b).det) (J : Rim p ↪o Fin (d+1))
    (q : Fin (d+1) → Rim p) (groups : Exterior.groups (m := 4*p+3) J q)
    (w : Bits F) (pin : ∀ j ∉ Set.range b, w j = 0) (y : Bits (GridPoint (p+1))) :
    let P := ((R.submatrix id b)⁻¹ * H).submatrix id J
    R *ᵥ w = H *ᵥ gaps d ((y ∘ LinkedTest.boundary) ∘ q) ↔
      w ∘ b = P *ᵥ (differences y ∘ rimEdge) := by
  intro P
  let A := R.submatrix id b
  have restrict : A *ᵥ (w ∘ b) = R *ᵥ w := by
    funext i
    refine Fintype.sum_of_injective b b.injective _ _ ?_ (fun _ ↦ rfl)
    intro j hj
    rw [pin j hj,mul_zero]
  have table : (A⁻¹ * H) *ᵥ gaps d ((y ∘ LinkedTest.boundary) ∘ q) =
      P *ᵥ (differences y ∘ rimEdge) := by
    funext i
    have trace : gaps (4*p+3) (LinkedTest.edges y) = differences y ∘ rimEdge :=
      by rw [boundaryTests_aux_difference]; exact LinkedTest.traceBoundary y
    rw [← trace]
    exact Exterior.readTable J q groups (LinkedTest.edges y) ((A⁻¹ * H) i)
  rw [← restrict,← table,← mulVec_mulVec]
  constructor
  · intro h
    rw [← h,mulVec_mulVec,nonsing_inv_mul _ inv,one_mulVec]
  intro h
  rw [h,mulVec_mulVec,mul_nonsing_inv _ inv,one_mulVec]

end
open Shared in
private theorem cylindricalGrids_aux_minor [Fintype E] [Fintype I] [Fintype F] {d p : ℕ}
    {B : Fin (d+1) × Fin (p+2) → Set U} (h : Model G (cylinder d (p+1)) B)
    (o : Fin (d+1) → U) (root : ∀ i, o i ∈ B (i,0))
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (d+1)) (ZMod 2))
    (b : I ↪ F) (inv : IsUnit (R.submatrix id b).det) (J : Rim p ↪o Fin (d+1))
    (V : BinarySpace (E ⊕ F)) (space : cylinderSpace G o R H V) : gridMinor V R H b J := by
  obtain ⟨q,C,groups,square,touch⟩ := cylindricalGrids_aux_fold h o root J
  obtain ⟨Z,f,off,descend,lift,eval⟩ := cylindricalGrids_aux_grid square
  let Y : Set (E ⊕ F) := {j | Sum.elim (· ∈ Z) (· ∉ Set.range b) j}
  let readout : I ⊕ GridEdge (p+1) → E ⊕ F := Sum.elim (Sum.inr ∘ b) (Sum.inl ∘ f)
  have inj : Injective readout := by
    rintro (i|e) (j|l) <;> simp [readout,b.injective.eq_iff,f.injective.eq_iff]
  have away (j) : readout j ∉ Y := by
    cases j with
    | inl i => exact not_not.mpr (Set.mem_range_self i)
    | inr e => exact off e
  let idx : I ⊕ GridEdge (p+1) ↪ ↥(Yᶜ) :=
    ⟨fun j ↦ ⟨readout j,away j⟩,fun _ _ h ↦ inj (congrArg (Subtype.val : ↥(Yᶜ) → _) h)⟩
  let P := ((R.submatrix id b)⁻¹ * H).submatrix id J
  refine ⟨(sect V Yᶜ).map (read (ZMod 2) idx),?_,Y,idx,fun _ ↦ rfl,fun e ↦ ⟨f e,rfl⟩,rfl⟩
  have equal : (sect V Yᶜ).map (read (ZMod 2) idx) = Grid.pinRead V Y readout := by
    rw [sect,compl_compl,proj,← Submodule.map_comp]
    rfl
  intro z
  rw [equal,Grid.mem_pinRead]
  constructor
  · rintro ⟨w,hw,pin,rfl⟩
    obtain ⟨x,left,right⟩ := (space w).mp hw
    obtain ⟨y,flat⟩ := descend x (fun e he ↦ (congrFun left e).symm.trans (pin (.inl e) he))
    have op : x ∘ o = (y ∘ LinkedTest.boundary) ∘ q := funext fun i ↦ flat _ _ (touch i)
    rw [op] at right
    have eq := (cylindricalGrids_aux_table R H b inv J q groups (w ∘ Sum.inr)
      (fun i hi ↦ pin (.inr i) hi) y).mp right
    refine ⟨y,?_⟩
    funext j
    cases j with
    | inl i => exact congrFun eq.symm i
    | inr e => exact (congrFun (eval x y flat) e).symm.trans (congrFun left (f e)).symm
  rintro ⟨y,rfl⟩
  obtain ⟨x,zero,flat⟩ := lift y
  let w := P.mulVec (differences y ∘ rimEdge)
  let z := extend b w (0 : Bits F)
  have keep : z ∘ b = w := funext fun i ↦ b.injective.extend_apply w 0 i
  have drop (i) (hi : i ∉ Set.range b) : z i = 0 := by
    exact Function.extend_apply' (f := b) w 0 i hi
  refine ⟨Sum.elim (G.gradient (ZMod 2) x) z,(space _).mpr ⟨x,rfl,?_⟩,?_,?_⟩
  · have op : x ∘ o = (y ∘ LinkedTest.boundary) ∘ q := funext fun i ↦ flat _ _ (touch i)
    rw [op]
    exact (cylindricalGrids_aux_table R H b inv J q groups z drop y).mpr keep
  · rintro (e|i) he
    · exact zero e he
    exact drop i he
  funext j
  cases j with
  | inl i => exact congrFun keep i
  | inr e => exact congrFun (eval x y flat) e

section

open Shared.WallGraph Shared.Traversal
open Shared
open Set

private theorem cylindricalGrids_aux_whole {m : ℕ} {p : Fin (m+1) → U}
    (step : ∀ i : Fin m, Adj G.tail G.head univ (p i.castSucc) (p i.succ)) :
    whole G.tail G.head (range p) := by
  intro w eq
  have h (i) : w (p 0) = w (p i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (eq _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ (step i))
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (h i).symm.trans (h j)

private theorem cylindricalGrids_aux_convert {d t : ℕ} (p : Fin (d+1) → U)
    {B : Cylinder.Site d t → Set U}
    (model : Shared.WallGraph.Model G.tail G.head univ Cylinder.origin Cylinder.dest B)
    (root : ∀ i, p i ∈ B (Cylinder.contacts t i)) :
    ∃ A, Disk.Model G (cylinder d t) A ∧ ∀ i, p i ∈ A (i,0) := by
  refine ⟨B ∘ Prod.swap,⟨?_,?_,?_⟩,root⟩
  · exact fun i j ne ↦ disjoint_left.mpr fun x h k ↦
      ne (Prod.swap_injective (model.apart _ _ x h k))
  · intro v
    refine ⟨model.live _,?_⟩
    intro x hx y hy
    let K := {y | G.reaches (B v.swap) univ x y}
    refine (model.tied v.swap).closed K hx ⟨hx,hx,.refl⟩ ?_ hy
    rintro a ha h b hb ⟨e,_,he⟩
    exact ⟨hx,hb,h.2.2.tail ⟨ha,hb,e,trivial,he⟩⟩
  intro e
  have choose (e : Cylinder.Step d t) : ∃ f x y, x ∈ B (Cylinder.origin e) ∧
      y ∈ B (Cylinder.dest e) ∧ G.joins f x y := by
    obtain ⟨x,hx,y,hy,f,_,he⟩ := model.crosses e
    exact ⟨f,x,y,hx,hy,he⟩
  cases e with
  | inl i => exact choose (.inl i.swap)
  | inr i => exact choose (.inr i.swap)

end

section

open Shared Shared.WallGraph Shared.Traversal
open Set

private theorem cylindricalGrids_aux_subset {K S A : Set Sphere} (hs : S ∈ components Kᶜ)
    (conn : IsPreconnected A) (sub : A ⊆ Kᶜ) {x} (ha : x ∈ A) (hx : x ∈ S) : A ⊆ S := by
  obtain ⟨z,_,rfl⟩ := hs
  exact (conn.subset_connectedComponentIn ha sub).trans (connectedComponentIn_eq hx).symm.subset

private def cylindricalGrids_aux_clear (L : Drawing G) (K : Set Sphere) (x : U) :=
  L.atV x ∉ K ∧ ∀ e, L.atV x ∈ L.edge e → L.edge e ∩ K ⊆ range L.atV

private theorem cylindricalGrids_aux_free (L : Drawing G) (C : Cycle G) {x} (hx : x ∉ range C.v) :
    cylindricalGrids_aux_clear L (C.trace L) x := by
  refine ⟨fun h ↦ hx ((DrawingFacts.ring_trace L C x).mp h),?_⟩
  rintro e he w ⟨hw,h⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact L.intersections e (C.e j) (fun eq ↦ hx ((DrawingFacts.ring_trace L C _).mp
    (mem_iUnion.mpr ⟨j,eq ▸ he⟩))) ⟨hw,hj⟩

private theorem cylindricalGrids_aux_carry (L : Drawing G) {K S : Set Sphere} (hs : S ∈ components Kᶜ)
    {A : Set U} (tied : whole G.tail G.head A) (free : ∀ x ∈ A, cylindricalGrids_aux_clear L K x)
    {x} (hx : x ∈ A) (sx : L.atV x ∈ S) : ∀ y ∈ A, L.atV y ∈ S := by
  suffices h : A ⊆ L.atV ⁻¹' S from fun _ hy ↦ h hy
  apply Tied.closed tied _ hx sx
  rintro u hu h v hv ⟨e,_,he⟩
  by_cases ne : u = v
  · exact ne ▸ h
  obtain ⟨l,r,conn⟩ := DrawingFacts.arc (DrawingFacts.edge L (show G.joins e u v from he) ne)
  refine cylindricalGrids_aux_subset hs conn ?_ l h r
  intro z hz hit
  obtain ⟨w,rfl⟩ := (free _ hu).2 e l ⟨hz,hit⟩
  rcases DrawingFacts.vertexOnEdge L (show G.joins e u v from he) _ hz with rfl|rfl
  · exact (free _ hu).1 hit
  exact (free _ hv).1 hit

private theorem cylindricalGrids_aux_nest {d k : ℕ} (L : Drawing G) (D E : Set Sphere)
    (p : Fin (d+1) → U) (outer : Circular (frontier D) (L.atV ∘ p))
    (C : Fin k → Cycle G) (S : Fin k → Set Sphere)
    (dis : Pairwise fun i j ↦ Disjoint (range (C i).v) (range (C j).v))
    (apart : ∀ i, (C i).trace L ⊆ (D ∪ E)ᶜ ∧ S i ∈ components ((C i).trace L)ᶜ ∧
      frontier E ⊆ S i ∧ ∃ T ∈ components ((C i).trace L)ᶜ, T ≠ S i ∧ frontier D ⊆ T)
    (nested : ∀ i j, i < j → (C j).trace L ⊆ S i)
    (d₀ : ClosedDisk D) (e₀ : ClosedDisk E) :
    Journey.Nest G.tail G.head p (L.atV ⁻¹' frontier E) (fun i ↦ range (C i).v) := by
  have tied (i) : whole G.tail G.head (range (C i).v) := by
    apply cylindricalGrids_aux_whole
    intro j
    have h := (C i).joins j.castSucc
    rw [next,Fin.lastCases_castSucc] at h
    exact ⟨_,trivial,h⟩
  have rim (i) : L.atV (p i) ∈ frontier D := outer.2.1 ⟨i,rfl⟩
  have tr (i) (x) (hx : x ∈ range (C i).v) := (DrawingFacts.ring_trace L _ x).mpr hx
  refine ⟨dis,tied,?_,?_,?_⟩
  · intro i
    apply disjoint_left.mpr
    rintro _ hx ⟨j,rfl⟩
    exact (apart i).1 (tr _ _ hx) (.inl ((DrawingFacts.cap d₀).1.frontier_subset (rim j)))
  · exact fun i ↦ disjoint_left.mpr fun x hx he ↦
      (apart i).1 (tr _ _ hx) (.inr ((DrawingFacts.cap e₀).1.frontier_subset he))
  intro i A ta left right
  obtain ⟨T,ht,ne,fd⟩ := (apart i).2.2.2
  have before (j) (lt : j < i) : (C j).trace L ⊆ T := by
    obtain ⟨W,hw,diff,fw⟩ := (apart j).2.2.2
    have sub : W ⊆ ((C i).trace L)ᶜ := fun z hz h ↦
      diff (DrawingFacts.ring_same hw (apart j).2.1 hz (nested _ _ lt h))
    have off : (C j).trace L ⊆ ((C i).trace L)ᶜ := fun z hz h ↦
      (DrawingFacts.component (apart j).2.1).1 (nested j i lt h) hz
    have cl : closure W ⊆ ((C i).trace L)ᶜ := by
      rw [DrawingFacts.componentClosure (DrawingFacts.ring_curve L (C j)) hw]
      exact union_subset sub off
    have s := cylindricalGrids_aux_subset ht (DrawingFacts.component hw).2.isPreconnected.closure cl
      (subset_closure (fw (rim 0))) (fd (rim 0))
    rw [DrawingFacts.componentClosure (DrawingFacts.ring_curve L (C j)) hw] at s
    exact subset_union_right.trans s
  obtain ⟨x,hx,sx⟩ : ∃ x ∈ A, L.atV x ∈ T := by
    rcases left with ⟨x,⟨j,rfl⟩,hx⟩|⟨j,lt,x,hx,h⟩
    · exact ⟨_,hx,fd (rim j)⟩
    exact ⟨x,h,before j lt (tr _ _ hx)⟩
  obtain ⟨y,hy,sy⟩ : ∃ y ∈ A, L.atV y ∈ S i := by
    rcases right with ⟨y,h,h'⟩|⟨j,lt,y,h,h'⟩
    · exact ⟨_,h',(apart i).2.2.1 h⟩
    exact ⟨_,h',nested i j lt (tr _ _ h)⟩
  by_contra miss
  have free (z) (hz : z ∈ A) := cylindricalGrids_aux_free L (C i) (x := z) fun h ↦ miss ⟨_,h,hz⟩
  exact ne (DrawingFacts.ring_same ht (apart i).2.1 (cylindricalGrids_aux_carry L ht ta free hx sx y hy) sy)

end

section

open PlaneWall Set

private theorem cylindricalGrids_aux_arc {P : PolygonalPath} {x y : ℂ} (h : P.Arc x y) :
    Arc (liftPlane (locus P.parts)) x y ∧ Polygonal (liftPlane (locus P.parts)) := by
  obtain ⟨size,rfl,rfl,_,simple⟩ := h
  have part (j) (hj : j < P.n) :
      Arc (liftPlane (linePart (P.step j))) (P.w j) (P.w (j+1)) := by
    have c := transportOfTests_aux_line (P.w j) (P.w (j+1))
    have inj : Injective ((OnePoint.some : ℂ → Sphere) ∘
        (AffineMap.lineMap (P.w j) (P.w (j+1)) : ℝ → ℂ)) :=
      OnePoint.coe_injective.comp (AffineMap.lineMap_injective ℝ (simple.1 j hj))
    have a := DrawingFacts.arcOfInterval _ zero_lt_one c.1.continuousOn inj.injOn
    rw [c.2] at a
    simp only [comp_apply,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] at a
    exact a
  let A (k : ℕ) := ⋃ j ∈ Iio k, liftPlane (linePart (P.step j))
  have arc (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ P.n) : Arc (A k) (P.w 0) (P.w k) := by
    induction k,hk using Nat.le_induction with
    | base =>
      unfold A
      rw [show Iio (1 : ℕ) = {0} by ext; simp,biUnion_singleton]
      exact part _ size
    | succ k h ih =>
      have eq : A (k+1) = A k ∪ liftPlane (linePart (P.step k)) := by
        unfold A
        rw [show Iio (k+1) = Iio k ∪ {k} by ext; simp,biUnion_union,biUnion_singleton]
      rw [eq]
      refine transportOfTests_aux_concat (ih (by omega)) (part k kn) ?_
      rintro z ⟨hz,⟨u,hu,rfl⟩⟩
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hz
      have h' : u ∈ linePart (P.step i) := OnePoint.coe_injective.mem_set_image.mp hi'
      rcases simple.2 i k hi kn ⟨h',hu⟩ with ⟨_,eq⟩|⟨bad,_⟩
      · rw [eq]
      exact bad.elim
  have eq : liftPlane (locus P.parts) = A P.n := by
    ext z
    simp only [A,liftPlane,locus,PolygonalPath.parts,mem_iUnion,mem_image,
      Finset.mem_image,Finset.mem_range,mem_Iio]
    constructor
    · rintro ⟨w,⟨_,⟨i,hi,rfl⟩,hw⟩,rfl⟩
      exact ⟨_,hi,_,hw,rfl⟩
    rintro ⟨j,hj,w,hw,rfl⟩
    exact ⟨_,⟨_,⟨j,hj,rfl⟩,hw⟩,rfl⟩
  exact ⟨eq.symm ▸ arc _ size le_rfl, P.parts,by rw [liftPlane,locus,image_iUnion₂]; rfl⟩

private theorem cylindricalGrids_aux_chord {D : Set Sphere} (d : ClosedDisk D)
    {x y : ℂ} (hx : (x : Sphere) ∈ frontier D) (hy : (y : Sphere) ∈ frontier D) (ne : x ≠ y) :
    ∃ P : PolygonalPath, P.Arc x y ∧
      liftPlane (locus P.parts) \ {(x : Sphere),(y : Sphere)} ⊆ interior D := by
  have poly : PolygonalDisk D := by
    obtain ⟨p,_,_,h,eq⟩ := transportOfTests_aux_partition (x := x) (y := x) (A := frontier D)
      (by rw [ite_eq_left rfl]; exact ⟨(DrawingFacts.cap d).2.1,hx⟩)
      (DrawingFacts.cap d).2.2.1 Subset.rfl
    rw [ite_eq_left rfl] at h
    refine ⟨p,interior D,h,?_,(annuli_aux_regular d).symm⟩
    unfold Side
    rw [eq]
    exact (DrawingFacts.cap d).2.2.2
  obtain ⟨P,h,s⟩ := polygonalPaths.2.2 _ _ _ poly hx (.inl hy) ne
  refine ⟨P,h,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,no⟩
  refine s ⟨z,⟨hz,?_⟩,rfl⟩
  intro m
  apply no
  rcases m with rfl|eq
  · exact .inl rfl
  exact .inr (congrArg (OnePoint.some : ℂ → Sphere) (mem_singleton_iff.mp eq))

end

section

open Set

private theorem cylindricalGrids_aux_long {d : ℕ} (hd : 3 ≤ d+1) {D : Set Sphere} (disk : ClosedDisk D)
    {v : Fin (d+1) → Sphere} (circ : Circular (frontier D) v) (i : Fin (d+1)) :
    ∃ A B, Arc A (v i) (v (next d i)) ∧ Arc B (v i) (v (next d i)) ∧
      A ∪ B = frontier D ∧ A ∩ B = {v i,v (next d i)} ∧
      ∀ j, i ≠ j → next d i ≠ j → v j ∈ B := by
  obtain ⟨inj,sub,order⟩ := circ
  obtain ⟨X,arc,union,meet⟩ := order.resolve_left (by omega)
  have mem (j) : v j ∈ frontier D := sub ⟨j,rfl⟩
  have ne := (DrawingFacts.arcFacts (arc i)).1
  obtain ⟨A,B,a,b,c,c'⟩ := annuli_aux_split disk (mem i) (mem _) ne
  have off (j) (ij : i ≠ j) (nj : next d i ≠ j) : v j ∉ X i := by
    intro h
    have pair : v j = v i ∨ v j = v (next d i) :=
      (meet i j ij ⟨h,(DrawingFacts.arc (arc j)).1⟩).1
    exact pair.elim (fun e ↦ ij (inj e.symm)) (fun e ↦ nj (inj e.symm))
  let Y := X i \ {v i, v (next d i)}
  have conn : IsConnected Y := (DrawingFacts.arcFacts (arc i)).2.2.2.2.2.1
  have cl : closure Y = X i := (DrawingFacts.arcFacts (arc i)).2.2.2.2.2.2
  have cov : Y ⊆ A ∪ B := sdiff_subset.trans ((subset_iUnion X i).trans
    (union.subset.trans c.symm.subset))
  have one : X i ⊆ A ∨ X i ⊆ B := by
    rw [← cl]
    have ca := (annuli_aux_interval a).1
    have cb := (annuli_aux_interval b).1
    by_cases h : Y ⊆ A
    · exact .inl (closure_minimal h ca)
    right
    apply closure_minimal _ cb
    obtain ⟨w,hw,hw'⟩ := not_subset.mp h
    intro z hz
    by_contra miss
    obtain ⟨u,hu,m⟩ := isPreconnected_closed_iff.mp conn.isPreconnected A B ca cb cov
      ⟨z,hz,(cov hz).resolve_right miss⟩ ⟨w,hw,(cov hw).resolve_left hw'⟩
    exact hu.2 (c'.subset m)
  obtain ⟨l,r,s⟩ := DrawingFacts.arc (arc i)
  rcases one with h|h
  · have small := DrawingFacts.arcMin a h s l r
    exact ⟨_,_,a,b,c,c',fun j ij nj ↦
      (c.symm.subset (mem j)).resolve_left fun m ↦ off j ij nj (small m)⟩
  have small := DrawingFacts.arcMin b h s l r
  exact ⟨_,_,b,a,(union_comm ..).trans c,(inter_comm ..).trans c',fun j ij nj ↦
    (c.symm.subset (mem j)).resolve_right fun m ↦ off j ij nj (small m)⟩

-- Close two successive tracks by a chord in each cap. The long outer arc
-- lies on the side containing all the other starting vertices.
private theorem cylindricalGrids_aux_outside {d : ℕ} (hd : 3 ≤ d+1) {D : Set Sphere} (disk : ClosedDisk D)
    {v : Fin (d+1) → Sphere} (circ : Circular (frontier D) v) (i : Fin (d+1))
    {Z Y : Set Sphere} (z : Arc Z (v i) (v (next d i))) (poly : Polygonal Z)
    (inD : Z \ {v i,v (next d i)} ⊆ interior D)
    (off : Disjoint (interior D) Y) (curve : Curve (Z ∪ Y))
    (miss : ∀ j, i ≠ j → next d i ≠ j → v j ∉ Z ∪ Y) :
    ∃ T ∈ components (Z ∪ Y)ᶜ, ∀ j, i ≠ j → next d i ≠ j → v j ∈ T := by
  obtain ⟨A,B,a,b,c,meet,all⟩ := cylindricalGrids_aux_long hd disk circ i
  obtain ⟨S,U,_,pair,_,_,_,du,_,bd,cover,seam⟩ :=
    jordanCurvesAndCrosscuts.2 _ _ _ _ _ _ disk (DrawingFacts.arcFacts z).1 (circ.2.1 ⟨_,rfl⟩)
      (circ.2.1 ⟨_,rfl⟩) z poly inD a b c meet
  have m : U ∈ components (interior D \ Z) := pair.symm.subset (.inr rfl)
  obtain ⟨p,hp,rfl⟩ := m
  let V := connectedComponentIn (interior D \ Z) p
  have sub : V ⊆ (Z ∪ Y)ᶜ := by
    intro x hx
    have h := connectedComponentIn_subset _ _ hx
    exact fun k ↦ k.elim h.2 (fun hy ↦ disjoint_left.mp off h.1 hy)
  have mem : p ∈ (Z ∪ Y)ᶜ := sub (mem_connectedComponentIn hp)
  let T := connectedComponentIn (Z ∪ Y)ᶜ p
  have comp : T ∈ components (Z ∪ Y)ᶜ := ⟨p,mem,rfl⟩
  have cl : closure V ⊆ closure T := closure_mono
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp) sub)
  rw [DrawingFacts.componentClosure curve comp] at cl
  refine ⟨T,comp,fun j ij nj ↦ ?_⟩
  have h := (DrawingFacts.cap du).1.frontier_subset (bd.symm.subset (.inr (all j ij nj)))
  exact (cl h).resolve_right (miss _ ij nj)

end

section

open Set Shared Shared.WallGraph Shared.Traversal

private theorem cylindricalGrids_aux_links {d : ℕ} (hd : 3 ≤ d+1)
    {p : Fin (d+1) → U} {Y : Set U} (Q : Journey.Family G.tail G.head p Y)
    (R : Set U)
    (paths : ∀ i, ∃ D C : Set U,
      (∀ j, Angular.off i j → (Q.line j).used ⊆ D) ∧
      (∀ A, whole G.tail G.head A → Disjoint A (Q.line i).used →
        Disjoint A (Q.line (next d i)).used → (A ∩ D).Nonempty → A ⊆ D) ∧
      Angular.Bridge G.tail G.head (Angular.internal G.tail G.head (R \ D))
        (Q.line i).used (Q.line (next d i)).used C) :
    ∃ C, Journey.Links Q R C := by
  choose D C dark carry bridge using paths
  have sub (i) : C i ⊆ R \ D i := by
    intro x hx
    rcases Angular.bridgeEdge (bridge i) hx with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact he.1
    exact he.2
  have avoid (i j) (ne : i ≠ j) : Disjoint (C i) (Q.line j).used := by
    by_cases eq : next d i = j
    · subst j
      exact (bridge i).stop
    exact disjoint_left.mpr fun x h k ↦ (sub i h).2 (dark i j ⟨ne,eq⟩ k)
  have tied (i) := (bridge i).tied.more (subset_univ _)
  refine ⟨C,fun i x h ↦ (sub i h).1,tied,?_,fun i ↦ (bridge i).start,?_,avoid⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x xc xd
    apply (sub j xd).2
    rcases (Angular.distinct (m := d) (by omega) i).2 j ne with left | right
    · obtain ⟨z,zi,zc⟩ := (bridge i).start
      exact carry j _ (tied i) (avoid i j ne) (avoid i _ left.2.symm)
        ⟨z,zc,dark j i left zi⟩ xc
    obtain ⟨_,_,z,zi,_,tail⟩ := (bridge i).last
    have dis (k) (hk : k ≠ next d i) :
        Disjoint (insert z (C i \ (Q.line i).used)) (Q.line k).used := by
      apply disjoint_left.mpr
      rintro w (rfl | hw) wk
      · exact disjoint_left.mp (Q.dis hk) wk zi
      by_cases eq : i = k
      · exact hw.2 (eq.symm ▸ wk)
      exact disjoint_left.mp (avoid i k eq) hw.1 wk
    have miss := disjoint_left.mp (avoid j i ne.symm) xd
    exact carry j _ (tail.more (subset_univ _)) (dis j right.1) (dis _ right.2)
      ⟨z,mem_insert _ _,dark j _ right zi⟩ (mem_insert_of_mem _ ⟨xc,miss⟩)
  intro i
  obtain ⟨x,hx,z,hz,⟨e,he,edge⟩,_⟩ := (bridge i).last
  refine ⟨x,hx,z,⟨?_,hz⟩,e,mem_univ _,edge⟩
  rcases edge with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact he.2.1
  exact he.1.1

private theorem cylindricalGrids_aux_first [Fintype U] {d t : ℕ}
    (L : Drawing G) (D₁ D₂ : Set Sphere) (o : Fin (d+1) → U) (hc : crossing L D₁ D₂ o t)
    (connect : ∀ (Q : Journey.Family G.tail G.head o (L.atV ⁻¹' frontier D₂))
      (C : Cycle G) (S : Set Sphere), C.trace L ⊆ (D₁ ∪ D₂)ᶜ → S ∈ components (C.trace L)ᶜ →
      frontier D₂ ⊆ S → (∃ T ∈ components (C.trace L)ᶜ, T ≠ S ∧ frontier D₁ ⊆ T) →
      ∃ A, Journey.Links Q (range C.v) A) :
    ∃ B, Disk.Model G (cylinder d t) B ∧ ∀ i, o i ∈ B (i,0) := by
  obtain ⟨⟨d₁,d₂,_⟩,circ,⟨P,dis,ends⟩,C,S,dj,sep,nest⟩ := hc
  let R := fun j ↦ range (C j).v
  have h := cylindricalGrids_aux_nest L D₁ D₂ o circ C S dj sep nest d₁ d₂
  have paths : Journey.Paths G.tail G.head o (L.atV ⁻¹' frontier D₂) := by
    refine ⟨fun i ↦ range (P i).v,dis,fun i ↦ ⟨cylindricalGrids_aux_whole (G := G) ?_,
      ⟨0,(ends i).1⟩,_,(ends i).2,Fin.last _,rfl⟩⟩
    exact fun j ↦ ⟨_,trivial,(P i).step j⟩
  obtain ⟨Q,s,proper⟩ := Journey.ordered (t := t+1) G.tail G.head o _ R h paths le_rfl
  choose A links using fun j : Fin (t+1) ↦ connect Q (C (s j)) (S (s j)) (sep _).1
    (sep _).2.1 (sep _).2.2.1 (sep _).2.2.2
  have hit (i) (j : Fin (t+1)) : meets ((R ∘ s) j) (Q.line i).used := by
    obtain ⟨x,hx,hc⟩ := (links j).first i
    exact ⟨x,(links j).onRing i hc,hx⟩
  obtain ⟨B,posts⟩ := Journey.radial Q (R ∘ s) hit proper
  obtain ⟨M,hm,root⟩ := Journey.assemble Q (R ∘ s) B A posts
    (fun _ _ ne ↦ h.apart (s.injective.ne ne)) links
  exact cylindricalGrids_aux_convert o hm root

end

section

open PlaneWall Set
open BinaryCharts (SideOnFace)
open scoped Topology

private theorem cylindricalGrids_aux_limit {P : PolygonalPath} {b : Bool} {R : Set Sphere}
    (h : SideOnFace P b R) : (DrawingFacts.mid P : Sphere) ∈ closure R := by
  obtain ⟨r,hr,side⟩ := h
  let f (t : ℝ) : Sphere := ↑(DrawingFacts.mid P + t •
    (if b then Complex.I * (P.w 1 - P.w 0) else -(Complex.I * (P.w 1 - P.w 0))))
  have cont : Continuous f := OnePoint.continuous_coe.comp (by fun_prop :
    Continuous fun t : ℝ ↦ DrawingFacts.mid P + t •
      (if b then Complex.I * (P.w 1 - P.w 0) else -(Complex.I * (P.w 1 - P.w 0))))
  have mem : f 0 ∈ closure R := by
    apply isClosed_closure.mem_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact subset_closure (side t ht)
  simpa [f] using mem

private theorem cylindricalGrids_aux_near {K S A H : Set Sphere} (hc : Curve K) (hs : S ∈ components Kᶜ)
    (ha : K ⊆ A) (face : H ∈ components Aᶜ) {z} (hz : z ∈ closure H) (miss : z ∉ K) :
    H ⊆ S ↔ z ∈ S := by
  constructor
  · intro sub
    have h := closure_mono sub hz
    rw [DrawingFacts.componentClosure hc hs] at h
    exact h.resolve_right miss
  intro h
  obtain ⟨sub,_,pre⟩ := DrawingFacts.component face
  have con := pre.subset_closure (subset_insert z H)
    (insert_subset hz subset_closure)
  exact (subset_insert z H).trans (cylindricalGrids_aux_subset hs con
    (insert_subset miss (sub.trans (compl_subset_compl.mpr ha))) (mem_insert _ _) h)

-- Every side of a drawn simple closed curve is incident with each of its open edges.
private theorem cylindricalGrids_aux_touch [Fintype U] [Fintype E]
    {A : PlaneWall.Graph U E} {v : U → ℂ} {P : E → PolygonalPath}
    (h : PlaneWall.Drawing A v P) {faces : E → Set (Set Sphere)}
    (edge : EdgeSides A v P faces) {K S : Set Sphere} (curve : Curve K) (hs : S ∈ components Kᶜ)
    (subK : K ⊆ liftPlane (locus (drawingParts P) ∪ range v))
    (e : E) (onK : liftPlane (locus (P e).parts) ⊆ K) :
    ∃ H ∈ faces e, H ⊆ S := by
  let p := DrawingFacts.mid (P e)
  have onCurve : (p : Sphere) ∈ K := onK ⟨p,(DrawingFacts.edgeMidpoint h e).1,rfl⟩
  have frontier : (p : Sphere) ∈ closure S := by
    rw [DrawingFacts.componentClosure curve hs]
    exact .inr onCurve
  let B := range v ∪ ⋃ f ∈ ({e}ᶜ : Set E), locus (P f).parts
  have closed : IsClosed B := by
    refine (Set.finite_range v).isClosed.union ((Set.toFinite _).isClosed_biUnion ?_)
    intro f _
    apply (P f).parts.finite_toSet.isClosed_biUnion
    intro x _
    rw [linePart,segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have miss : p ∈ Bᶜ := by
    rintro (⟨q,eq⟩|hit)
    · exact (DrawingFacts.off h e).1 q eq.symm
    obtain ⟨f,ne,hf⟩ := mem_iUnion₂.mp hit
    exact (DrawingFacts.off h e).2 f (Ne.symm ne) hf
  obtain ⟨u,hu,good⟩ := planeLocalStructure.1 _ p (DrawingFacts.parts h) (DrawingFacts.segments h)
  obtain ⟨s,hs',sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p miss
  let r := min u (s/2)
  have hr : 0 < r := lt_min hu (half_pos hs')
  have rad := (good r ⟨hr,min_le_left ..⟩).1
  have far (q : U) : r < Dist.dist p (v q) := by
    by_contra! le
    have lt : Dist.dist (v q) p < s := by
      rw [dist_comm]
      exact le.trans_lt ((min_le_right ..).trans_lt (half_lt_self hs'))
    exact sub (Metric.mem_ball.mpr lt) (.inl (mem_range_self q))
  obtain ⟨X,Y,O,N,_,pair,_,ho,hn,xo,yn,eq⟩ :=
    edge e p (DrawingFacts.edgeMidpoint h e) r hr rad (fun q _ ↦ far q)
  obtain ⟨_,⟨z,hz,rfl⟩,zs⟩ := mem_closure_iff.mp frontier _
    (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball) ⟨p,Metric.mem_ball_self hr,rfl⟩
  have free : z ∉ locus (drawingParts P) := by
    intro hit
    obtain ⟨f,hf⟩ := (DrawingFacts.memLocus _).mp hit
    by_cases fe : f = e
    · subst f
      exact (DrawingFacts.component hs).1 zs (onK ⟨_,hf,rfl⟩)
    have near := (Metric.mem_ball.mp hz).trans ((min_le_right ..).trans_lt (half_lt_self hs'))
    exact sub (Metric.mem_ball.mpr near) (.inr (mem_iUnion₂.mpr ⟨f,fe,hf⟩))
  have zz : z ∈ Metric.ball p r \ locus (drawingParts P) := ⟨hz,free⟩
  rw [rad.2.2.2.1,pair,sUnion_pair] at zz
  rw [eq]
  rcases zz with zx|zy
  · obtain ⟨s,_,c⟩ := DrawingFacts.component ho
    exact ⟨_,.inl rfl,cylindricalGrids_aux_subset hs c (s.trans (compl_subset_compl.mpr subK))
      (xo ⟨_,zx,rfl⟩) zs⟩
  obtain ⟨s,_,c⟩ := DrawingFacts.component hn
  exact ⟨_,.inr rfl,cylindricalGrids_aux_subset hs c (s.trans (compl_subset_compl.mpr subK))
    (yn ⟨_,zy,rfl⟩) zs⟩

end

section

open PlaneWall Set
open BinaryCharts (SideOnFace)

private theorem cylindricalGrids_aux_dual [Fintype U] [Fintype E] (a b : E → U)
    {v : U → ℂ} {P : E → PolygonalPath}
    (draw : PlaneWall.Drawing (fun e t ↦ if t then b e else a e) v P)
    (H : E → Bool → Set Sphere) (side : ∀ e t, Face v P (H e t) ∧ SideOnFace (P e) t (H e t))
    (f : Set Sphere → ZMod 2) (w : Bits U) :
    Shared.Clique.cuts a b w ⬝ᵥ (fun e ↦ f (H e true) + f (H e false)) = 0 := by
  let J := ↥(range (uncurry H))
  let c (t : Bool) (e : E) : J := ⟨H e t,⟨(e,t),rfl⟩⟩
  have hf : ∀ j : J, Face v P j.val := by
    rintro ⟨_,⟨⟨e,t⟩,rfl⟩⟩
    exact (side e t).1
  have dual := (Shared.Transport.sphereDual ..).mp
    (DrawingFacts.cert a b (c true) (c false) v P draw Subtype.val Subtype.val_injective hf H side
      (fun _ ↦ .inl ⟨rfl,rfl⟩))
  have cut : Shared.Clique.cuts a b w ∈ Shared.WallGraph.graph a b := ⟨w,rfl⟩
  rw [dual,Shared.Binary.mem_dual] at cut
  rw [dotProduct_comm]
  exact cut _ ⟨f ∘ Subtype.val,rfl⟩

private theorem cylindricalGrids_aux_paint [Fintype U] [Fintype E] (L : Disk.Drawing G)
    (poly : L.polygonal) {K T C S : Set Sphere} (curve : Curve K) (ring : Curve C)
    (kt : T ∈ components Kᶜ) (cs : S ∈ components Cᶜ) (ks : K ⊆ L.image) (rs : C ⊆ L.image)
    (Z W : E) (zk : L.edge Z ⊆ K) (zs : L.edge Z ⊆ S)
    (ws : L.edge W ⊆ (S ∪ C)ᶜ) :
    ∃ z : Bits E, (∀ w, Shared.Clique.cuts G.tail G.head w ⬝ᵥ z = 0) ∧
      z Z = 1 ∧ z W = 0 ∧ ∀ e, z e ≠ 0 →
      ∃ p ∈ L.edge e, p ∉ range L.atV ∧ p ∉ T ∧ p ∈ K ∪ C := by
  choose v hv using poly.1
  have base : (fun u ↦ (v u : Sphere)) = L.atV := funext fun u ↦ (hv u).symm
  have iv : Injective v := by
    intro u w h
    exact L.atV.injective ((hv u).trans
      ((congrArg (OnePoint.some : ℂ → Sphere) h).trans (hv w).symm))
  obtain ⟨P,draw,each,im⟩ := DrawingFacts.draw G.tail G.head v iv L.edge
    (fun e ↦ by rw [← hv,← hv]; exact L.shape e)
    (fun e u hu ↦ L.vertices e u ((hv u).symm ▸ hu))
    (by rw [base]; exact L.intersections)
    (fun e ↦ ⟨_,poly.2 e,Set.Subset.rfl⟩)
  rw [base] at im
  change _ = L.image at im
  obtain ⟨faces,edge,_⟩ := planeLocalStructure.2 _ v P draw
  obtain ⟨H,good⟩ := DrawingFacts.faces draw edge
  have face (e t) : H e t ∈ components L.imageᶜ := by
    rw [← im]
    exact ((good e).2 t).1
  let m (e) : Sphere := DrawingFacts.mid (P e)
  have mid (e) : m e ∈ L.edge e := (each e).subset ⟨_,(DrawingFacts.edgeMidpoint draw e).1,rfl⟩
  have near (e t) : m e ∈ closure (H e t) := cylindricalGrids_aux_limit ((good e).2 t).2
  have onS (e t) (h : m e ∉ C) : H e t ⊆ S ↔ m e ∈ S :=
    cylindricalGrids_aux_near ring cs rs (face e t) (near e t) h
  have onT (e t) (h : m e ∉ K) : H e t ⊆ T ↔ m e ∈ T :=
    cylindricalGrids_aux_near curve kt ks (face e t) (near e t) h
  let f (A : Set Sphere) : ZMod 2 := if A ⊆ T then 0 else if A ⊆ S then 1 else 0
  refine ⟨_,cylindricalGrids_aux_dual G.tail G.head draw H (fun e ↦ (good e).2) f,?_,?_,?_⟩
  · have hits (A : Set Sphere) (ha : A ∈ components Kᶜ) :
        H Z true ⊆ A ∨ H Z false ⊆ A := by
      obtain ⟨F,hF,sub⟩ := cylindricalGrids_aux_touch draw edge curve ha (by rw [im]; exact ks)
        Z (by rw [each]; exact zk)
      rw [(good Z).1] at hF
      rcases hF with rfl|eq
      · exact .inl sub
      exact .inr ((mem_singleton_iff.mp eq) ▸ sub)
    obtain ⟨A,ha,ne,_⟩ := DrawingFacts.other curve kt
    have miss (b) (h : H Z b ⊆ A) : ¬ H Z b ⊆ T := by
      obtain ⟨x,hx⟩ := (DrawingFacts.component (face Z b)).2.1
      exact fun h' ↦ ne (DrawingFacts.ring_same ha kt (h hx) (h' hx))
    have both (b) : H Z b ⊆ S :=
      (onS Z b ((DrawingFacts.component cs).1 (zs (mid Z)))).mpr (zs (mid Z))
    rcases hits T kt with ht|ht <;> rcases hits A ha with hh|hh
    · exact (miss _ hh ht).elim
    · simp [f,ht,miss _ hh,both]
    · simp [f,ht,miss _ hh,both]
    exact (miss _ hh ht).elim
  · have no (b) : ¬ H W b ⊆ S := fun h ↦ ws (mid W) (.inl
      ((onS W b (fun k ↦ ws (mid W) (.inr k))).mp h))
    simp [f,no]
  intro e he
  have away : m e ∉ range L.atV := by
    rintro ⟨q,hq⟩
    rw [hv] at hq
    exact (DrawingFacts.off draw e).1 q (OnePoint.coe_injective hq.symm)
  refine ⟨_,mid e,away,?_,?_⟩
  · intro h
    have sub (t) := (onT e t ((DrawingFacts.component kt).1 h)).mpr h
    exact he (by simp [f,sub])
  by_contra h
  have eq : f (H e true) = f (H e false) := by
    simp only [f, onT e _ (fun k ↦ h (.inl k)), onS e _ (fun k ↦ h (.inr k))]
  apply he
  rw [eq]
  exact (by decide : ∀ x : ZMod 2, x + x = 0) _

end

section

open Set

private structure cylindricalGrids_aux_capArc (L : Drawing G) (D : Set Sphere) (x y : U)
    (Z : Set Sphere) : Prop where
  arc : Arc Z (L.atV x) (L.atV y)
  poly : Polygonal Z
  sub : Z ⊆ D
  inside : Z \ {L.atV x,L.atV y} ⊆ interior D
  meet : L.image ∩ Z ⊆ {L.atV x,L.atV y}

private theorem cylindricalGrids_aux_build (L : Drawing G) (poly : L.polygonal)
    {D : Set Sphere} (disk : ClosedDisk D) (off : Disjoint L.image (interior D))
    {x y} (hx : L.atV x ∈ frontier D) (hy : L.atV y ∈ frontier D) (ne : x ≠ y) :
    ∃ Z, cylindricalGrids_aux_capArc L D x y Z := by
  obtain ⟨u,hu⟩ := poly.1 x
  obtain ⟨v,hv⟩ := poly.1 y
  obtain ⟨P,h,inD⟩ := cylindricalGrids_aux_chord disk (hu ▸ hx : (u : Sphere) ∈ frontier D)
    (hv ▸ hy : (v : Sphere) ∈ frontier D)
    (fun eq ↦ ne (L.atV.injective (hu.trans ((congrArg (OnePoint.some : ℂ → Sphere) eq).trans hv.symm))))
  obtain ⟨a,p⟩ := cylindricalGrids_aux_arc h
  rw [← hu,← hv] at a inD
  refine ⟨_,a,p,?_,inD,?_⟩
  · intro z hz
    by_cases ends : z ∈ ({L.atV x,L.atV y} : Set Sphere)
    · apply (DrawingFacts.cap disk).1.frontier_subset
      rcases ends with rfl|eq
      · exact hx
      rwa [mem_singleton_iff.mp eq]
    exact interior_subset (inD ⟨hz,ends⟩)
  exact fun _ hz ↦ by_contra fun no ↦ disjoint_left.mp off hz.1 (inD ⟨hz.2,no⟩)

private def cylindricalGrids_aux_graph (G : Graph U E) (x y u v : U) : Graph U (E ⊕ Bool) :=
  ⟨Sum.elim G.tail (fun t ↦ if t then u else x), Sum.elim G.head (fun t ↦ if t then v else y)⟩

private theorem cylindricalGrids_aux_add (L : Drawing G) (poly : L.polygonal) {D D' Z W : Set Sphere}
    {x y u v : U} (a : cylindricalGrids_aux_capArc L D x y Z) (b : cylindricalGrids_aux_capArc L D' u v W)
    (apart : Disjoint D D') :
    ∃ M : Drawing (cylindricalGrids_aux_graph G x y u v), M.polygonal ∧ M.atV = L.atV ∧
      (∀ e, M.edge (.inl e) = L.edge e) ∧ M.edge (.inr false) = Z ∧ M.edge (.inr true) = W ∧
      M.image = L.image ∪ Z ∪ W := by
  let f := Sum.elim L.edge (fun t : Bool ↦ if t then W else Z)
  have ne : x ≠ y := fun h ↦ (DrawingFacts.arcFacts a.arc).1 (congrArg L.atV h)
  have ne' : u ≠ v := fun h ↦ (DrawingFacts.arcFacts b.arc).1 (congrArg L.atV h)
  have meet {D Z : Set Sphere} {x y} (arc : cylindricalGrids_aux_capArc L D x y Z) (e : E) :
      L.edge e ∩ Z ⊆ range L.atV := by
    rintro z ⟨h,k⟩
    rcases arc.meet ⟨.inr (mem_iUnion.mpr ⟨_,h⟩),k⟩ with rfl|eq
    · exact mem_range_self _
    exact ⟨_,(mem_singleton_iff.mp eq).symm⟩
  have vt {D Z : Set Sphere} {x y} (arc : cylindricalGrids_aux_capArc L D x y Z)
      (q : U) (h : L.atV q ∈ Z) : q = x ∨ q = y := by
    rcases arc.meet ⟨.inl (mem_range_self q),h⟩ with eq|eq
    · exact .inl (L.atV.injective eq)
    exact .inr (L.atV.injective (mem_singleton_iff.mp eq))
  refine ⟨⟨L.atV,f,?_,?_,?_⟩,⟨poly.1,?_⟩,rfl,fun _ ↦ rfl,rfl,rfl,?_⟩
  · rintro (e|(_|_))
    · exact L.shape e
    · simpa [cylindricalGrids_aux_graph,f,ne] using a.arc
    simpa [cylindricalGrids_aux_graph,f,ne'] using b.arc
  · rintro (e|(_|_))
    · exact L.vertices e
    · exact vt a
    exact vt b
  · rintro (e|(_|_)) (g|(_|_)) diff
    · exact L.intersections e g (fun h ↦ diff (congrArg Sum.inl h))
    · exact meet a e
    · exact meet b e
    · exact fun z h ↦ meet a g ⟨h.2,h.1⟩
    · exact (diff rfl).elim
    · exact fun z h ↦ (disjoint_left.mp apart (a.sub h.1) (b.sub h.2)).elim
    · exact fun z h ↦ meet b g ⟨h.2,h.1⟩
    · exact fun z h ↦ (disjoint_left.mp apart (a.sub h.2) (b.sub h.1)).elim
    exact (diff rfl).elim
  · rintro (e|(_|_))
    · exact poly.2 e
    · exact a.poly
    exact b.poly
  ext p
  simp only [Drawing.image,mem_union,mem_iUnion]
  constructor
  · rintro (h|⟨(e|(_|_)),h⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr ⟨e,h⟩))
    · exact .inl (.inr h)
    exact .inr h
  rintro (((h|⟨e,h⟩)|h)|h)
  · exact .inl h
  · exact .inr ⟨.inl e,h⟩
  · exact .inr ⟨.inr false,h⟩
  exact .inr ⟨.inr true,h⟩

end

section

open Set Shared Shared.WallGraph Shared.Traversal

private theorem cylindricalGrids_aux_track [Nonempty E] (L : Drawing G)
    {A : Set U} (tied : whole G.tail G.head A) {x u} (hx : x ∈ A) (hu : u ∈ A)
    (ne : x ≠ u) :
    ∃ P, Arc P (L.atV x) (L.atV u) ∧
      ∀ p ∈ P, ∃ e ∈ Angular.internal G.tail G.head A, p ∈ L.edge e := by
  obtain ⟨m,w,f,start,stop,inj,mem,step⟩ := transportOfTests_aux_travel tied hx hu
  have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact ne (start.symm.trans stop))
  have arc := (transportOfTests_aux_chain L w f 0 m pos inj (fun i h ↦ step i h.2)).1
  rw [start,stop] at arc
  refine ⟨_,arc,?_⟩
  intro p hp
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hp
  refine ⟨f i,?_,h⟩
  have a := mem i hi.2.le
  have b := mem (i+1) hi.2
  change G.tail (f i) ∈ A ∧ G.head (f i) ∈ A
  rcases step i hi.2 with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] <;> exact ⟨by assumption,by assumption⟩

private theorem cylindricalGrids_aux_barrier [Nonempty E] (L : Drawing G)
    {A B : Set U} (ta : whole G.tail G.head A) (tb : whole G.tail G.head B)
    (dis : Disjoint A B) {D D' Z W : Set Sphere} {x y u v : U}
    (a : cylindricalGrids_aux_capArc L D x y Z) (b : cylindricalGrids_aux_capArc L D' u v W)
    (hx : x ∈ A) (hy : y ∈ B) (hu : u ∈ A) (hv : v ∈ B)
    (apart : Disjoint D D') (free : Disjoint L.image (interior D)) :
    ∃ Y, Curve (Z ∪ Y) ∧ Disjoint (interior D) Y ∧ Y ⊆ L.image ∪ W ∧
      (∀ q, q ∉ A → q ∉ B → cylindricalGrids_aux_clear L (Z ∪ Y) q) ∧
      (∀ e, ¬ L.edge e ∩ (Z ∪ Y) ⊆ range L.atV →
        e ∈ Angular.internal G.tail G.head A ∨ e ∈ Angular.internal G.tail G.head B) := by
  have xu : x ≠ u := by
    rintro rfl
    exact disjoint_left.mp apart (a.sub (DrawingFacts.arc a.arc).1) (b.sub (DrawingFacts.arc b.arc).1)
  have yv : y ≠ v := by
    rintro rfl
    exact disjoint_left.mp apart (a.sub (DrawingFacts.arc a.arc).2.1) (b.sub (DrawingFacts.arc b.arc).2.1)
  obtain ⟨P,p,pe⟩ := cylindricalGrids_aux_track L ta hx hu xu
  obtain ⟨Q,q,qe⟩ := cylindricalGrids_aux_track L tb hy hv yv
  have vertex {H : Set U} {R : Set Sphere}
      (hit : ∀ z ∈ R, ∃ e ∈ Angular.internal G.tail G.head H, z ∈ L.edge e)
      {w} (h : L.atV w ∈ R) : w ∈ H := by
    obtain ⟨e,he,k⟩ := hit _ h
    rcases L.vertices _ _ k with rfl|rfl
    · exact he.1
    exact he.2
  have im {H : Set U} {R : Set Sphere}
      (hit : ∀ z ∈ R, ∃ e ∈ Angular.internal G.tail G.head H, z ∈ L.edge e) :
      R ⊆ L.image := by
    intro z h
    obtain ⟨e,_,k⟩ := hit _ h
    exact .inr (mem_iUnion.mpr ⟨e,k⟩)
  have pq : Disjoint P Q := by
    apply disjoint_left.mpr
    intro z h k
    obtain ⟨e,he,w⟩ := pe _ h
    obtain ⟨f,hf,t⟩ := qe _ k
    have ne : e ≠ f := by rintro rfl; exact disjoint_left.mp dis he.1 hf.1
    obtain ⟨r,rfl⟩ := L.intersections _ _ ne ⟨w,t⟩
    exact disjoint_left.mp dis (vertex pe h) (vertex qe k)
  have pw : Arc (P ∪ W) (L.atV x) (L.atV v) := by
    apply transportOfTests_aux_concat p b.arc
    rintro z ⟨h,k⟩
    rcases b.meet ⟨im pe h,k⟩ with r|r
    · exact r
    rw [mem_singleton_iff.mp r] at h
    exact (disjoint_left.mp dis (vertex pe h) hv).elim
  let Y := P ∪ W ∪ Q
  have arc : Arc Y (L.atV x) (L.atV y) := by
    apply transportOfTests_aux_concat pw (DrawingFacts.reverse q)
    rintro z ⟨h|h,k⟩
    · exact (disjoint_left.mp pq h k).elim
    rcases b.meet ⟨im qe k,h⟩ with r|r
    · rw [r] at k
      exact (disjoint_left.mp dis hu (vertex qe k)).elim
    exact mem_singleton_iff.mp r
  have sub : Y ⊆ L.image ∪ W := union_subset (union_subset_union (im pe) Subset.rfl)
    ((im qe).trans subset_union_left)
  have cond (e) (bad : ¬ L.edge e ∩ (Z ∪ Y) ⊆ range L.atV) :
      e ∈ Angular.internal G.tail G.head A ∨ e ∈ Angular.internal G.tail G.head B := by
    obtain ⟨z,⟨h,k⟩,miss⟩ := not_subset.mp bad
    have base : z ∈ L.image := .inr (mem_iUnion.mpr ⟨_,h⟩)
    have out {s t} (r : z ∈ ({L.atV s,L.atV t} : Set Sphere)) : False := by
      rcases r with rfl|eq
      · exact miss (mem_range_self _)
      exact miss ⟨_,(mem_singleton_iff.mp eq).symm⟩
    rcases k with k|((k|k)|k)
    · exact (out (a.meet ⟨base,k⟩)).elim
    · obtain ⟨f,hf,w⟩ := pe _ k
      have eq : e = f := by_contra fun ne ↦ miss (L.intersections e f ne ⟨h,w⟩)
      exact .inl (eq.symm ▸ hf)
    · exact (out (b.meet ⟨base,k⟩)).elim
    obtain ⟨f,hf,w⟩ := qe _ k
    have eq : e = f := by_contra fun ne ↦ miss (L.intersections e f ne ⟨h,w⟩)
    exact .inr (eq.symm ▸ hf)
  refine ⟨Y,cylindricalGrids_aux_circle a.arc arc ?_,?_,sub,?_,cond⟩
  · rintro z ⟨h,k⟩
    rcases sub k with r|r
    · exact a.meet ⟨r,h⟩
    exact (disjoint_left.mp apart (a.sub h) (b.sub r)).elim
  · apply disjoint_left.mpr
    intro z hz h
    rcases sub h with k|k
    · exact disjoint_left.mp free k hz
    exact disjoint_left.mp apart (interior_subset hz) (b.sub k)
  intro w wa wb
  have miss {s t} (sA : s ∈ A) (tB : t ∈ B)
      (r : L.atV w ∈ ({L.atV s,L.atV t} : Set Sphere)) : False := by
    rcases r with eq|eq
    · exact wa ((L.atV.injective eq).symm ▸ sA)
    exact wb ((L.atV.injective (mem_singleton_iff.mp eq)).symm ▸ tB)
  refine ⟨?_,?_⟩
  · have base : L.atV w ∈ L.image := .inl (mem_range_self w)
    rintro (h|((h|h)|h))
    · exact miss hx hy (a.meet ⟨base,h⟩)
    · exact wa (vertex pe h)
    · exact miss hu hv (b.meet ⟨base,h⟩)
    exact wb (vertex qe h)
  intro e h
  by_contra bad
  rcases cond e bad with k|k <;> rcases L.vertices e w h with rfl|rfl
  · exact wa k.1
  · exact wa k.2
  · exact wb k.1
  exact wb k.2

end

section

open Set Shared Shared.WallGraph Shared.Traversal

private theorem cylindricalGrids_aux_ringEdge (L : Drawing G) (C : Cycle G)
    {K T : Set Sphere} (curve : Curve K) (kt : T ∈ components Kᶜ)
    {e : E} (ne : G.tail e ≠ G.head e) (free : L.edge e ∩ K ⊆ range L.atV)
    {p} (hp : p ∈ L.edge e) (off : p ∉ range L.atV) (away : p ∉ T) (hit : p ∈ C.trace L) :
    e ∈ Angular.internal G.tail G.head (range C.v \ L.atV ⁻¹' T) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  have eq : e = C.e i := by_contra fun no ↦ off (L.intersections e _ no ⟨hp,hi⟩)
  let M := L.edge e \ {L.atV (G.tail e),L.atV (G.head e)}
  have facts := DrawingFacts.arcFacts (DrawingFacts.edge L (show G.joins e (G.tail e) (G.head e) from
    .inl ⟨rfl,rfl⟩) ne)
  have cl : closure M = L.edge e := facts.2.2.2.2.2.2
  have pm : p ∈ M := by
    refine ⟨hp,?_⟩
    rintro (rfl|r)
    · exact off (mem_range_self _)
    exact off ⟨_,(mem_singleton_iff.mp r).symm⟩
  have miss : M ⊆ Kᶜ := by
    rintro z ⟨hz,k⟩ h
    obtain ⟨u,rfl⟩ := free ⟨hz,h⟩
    rcases L.vertices e u hz with rfl|rfl
    · exact k (.inl rfl)
    exact k (.inr rfl)
  have ends (x) (hx : L.atV x ∈ L.edge e) : x ∈ range C.v \ L.atV ⁻¹' T := by
    refine ⟨(DrawingFacts.ring_trace L _ _).mp (mem_iUnion.mpr ⟨i,eq ▸ hx⟩),?_⟩
    intro h
    obtain ⟨U,hu,diff,pair⟩ := DrawingFacts.other curve kt
    have pU : p ∈ U := by
      have c : connectedComponentIn Kᶜ p ∈ components Kᶜ := ⟨p,miss pm,rfl⟩
      have m := mem_connectedComponentIn (miss pm)
      rw [pair] at c
      rcases c with r|r
      · exact (away (r ▸ m)).elim
      rwa [mem_singleton_iff.mp r] at m
    have sub := closure_mono (cylindricalGrids_aux_subset hu facts.2.2.2.2.2.1.2 miss pm pU)
    rw [cl,DrawingFacts.componentClosure curve hu] at sub
    exact diff (DrawingFacts.ring_same hu kt ((sub hx).resolve_right ((DrawingFacts.component kt).1 h)) h)
  exact ⟨ends _ (DrawingFacts.ring_contains L e).1,ends _ (DrawingFacts.ring_contains L e).2⟩

private theorem cylindricalGrids_aux_sends [Fintype E] {x y u v : U} (z : Bits (E ⊕ Bool))
    (closed : ∀ w, Clique.cuts (cylindricalGrids_aux_graph G x y u v).tail (cylindricalGrids_aux_graph G x y u v).head w ⬝ᵥ z = 0)
    (l : z (.inr false) = 1) (r : z (.inr true) = 0) :
    Angular.Sends G.tail G.head (z ∘ Sum.inl) x y := by
  intro w
  have h := closed w
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,l,r,mul_zero,mul_one,zero_add] at h
  change Clique.cuts G.tail G.head w ⬝ᵥ (z ∘ Sum.inl) + (w x + w y) = 0 at h
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h

end

section

open Set Shared Shared.WallGraph Shared.Traversal

private theorem cylindricalGrids_aux_bridge [Fintype U] [Fintype E] (L : Drawing G)
    (poly : L.polygonal) {A B : Set U} (dis : Disjoint A B) {D D' Z W : Set Sphere}
    {x y u v : U} (a : cylindricalGrids_aux_capArc L D x y Z) (b : cylindricalGrids_aux_capArc L D' u v W)
    (hx : x ∈ A) (hy : y ∈ B) (apart : Disjoint D D')
    {Y T : Set Sphere} (curve : Curve (Z ∪ Y)) (kt : T ∈ components (Z ∪ Y)ᶜ)
    (sub : Y ⊆ L.image ∪ W)
    (cond : ∀ e, ¬ L.edge e ∩ (Z ∪ Y) ⊆ range L.atV →
      e ∈ Angular.internal G.tail G.head A ∨ e ∈ Angular.internal G.tail G.head B)
    (C : Cycle G) {S : Set Sphere} (cs : S ∈ components (C.trace L)ᶜ)
    (zs : Z ⊆ S) (ws : W ⊆ (S ∪ C.trace L)ᶜ) :
    ∃ V, Angular.Bridge G.tail G.head
      (Angular.internal G.tail G.head (range C.v \ L.atV ⁻¹' T)) A B V := by
  obtain ⟨M,h,mv,me,mz,mw,im⟩ := cylindricalGrids_aux_add L poly a b apart
  have ks : Z ∪ Y ⊆ M.image := by
    rw [im]
    exact union_subset (subset_union_right.trans subset_union_left)
      (sub.trans (union_subset_union subset_union_left Subset.rfl))
  have rs : C.trace L ⊆ M.image := by
    rw [im]
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact .inl (.inl (.inr (mem_iUnion.mpr ⟨_,hj⟩)))
  obtain ⟨z,hz,one,zero,support⟩ := cylindricalGrids_aux_paint M h curve (DrawingFacts.ring_curve L C) kt cs ks rs
    (.inr false) (.inr true) (by rw [mz]; exact subset_union_left) (mz.subset.trans zs)
    (mw.subset.trans ws)
  obtain ⟨V,tied,l,r⟩ := Angular.follow _ _ _ _ _ (cylindricalGrids_aux_sends z hz one zero)
  refine Angular.bridgeCut G.tail G.head _ A B V dis ?_ ⟨x,hx,l⟩ ⟨y,hy,r⟩
  intro w hw
  apply tied w
  rintro s hs t ht ⟨e,he,adj⟩
  by_cases loop : G.tail e = G.head e
  · rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [loop]
    rw [loop]
  refine hw _ hs _ ht ⟨e,?_,adj⟩
  by_cases free : L.edge e ∩ (Z ∪ Y) ⊆ range L.atV
  · obtain ⟨p,hp,off,away,hit⟩ := support (.inl e) he
    rw [me] at hp
    rw [mv] at off
    exact .inl (.inl (cylindricalGrids_aux_ringEdge L C curve kt loop free hp off away
      (hit.resolve_left (fun k ↦ off (free ⟨hp,k⟩)))))
  exact (cond e free).imp Or.inr id

end

/-- Lemma 9.8 (Cylindrical grids). For d+1 disjoint paths and t+1 rings obtain
a rooted cylindrical minor in the given cyclic order. With t+1 = p+1 the chosen
4p gaps yield the stated square-grid reading minor. Here p is written a+1. -/
theorem cylindricalGrids [Fintype U] [Fintype E] (d t : ℕ) (hd : 3 ≤ d+1)
    (L : Drawing G) (D₁ D₂ : Set Sphere) (o : Fin (d+1) → U) (hc : crossing L D₁ D₂ o t) :
    (∃ B, Model G (cylinder d t) B ∧ ∀ i, o i ∈ B (i,0)) ∧
    (∀ a : ℕ, 3 ≤ a+1 → 4*(a+1) ≤ d+1 → t = a+1 →
      ∀ {I F : Type} [Fintype I] [Fintype F] (R : Matrix I F (ZMod 2))
        (H : Matrix I (Fin (d+1)) (ZMod 2)), LinearIndependent (ZMod 2) R.row →
      ∀ (b : I ↪ F), IsUnit (R.submatrix id b).det → ∀ (J : Rim a ↪o Fin (d+1))
        (V : BinarySpace (E ⊕ F)), cylinderSpace G o R H V → gridMinor V R H b J) := by
  have first : ∃ B, Model G (cylinder d t) B ∧ ∀ i, o i ∈ B (i,0) := by
    apply cylindricalGrids_aux_first L D₁ D₂ o hc
    intro Q C S avoid cs inner outer
    obtain ⟨R,cr,diff,outer⟩ := outer
    obtain ⟨⟨d₁,d₂,apart,poly,sub⟩,circ,_⟩ := hc
    let _ : Nonempty E := ⟨C.e 0⟩
    have free₁ : Disjoint L.image (interior D₁) :=
      Set.disjoint_left.mpr fun _ h k ↦ sub h (.inl k)
    have free₂ : Disjoint L.image (interior D₂) :=
      Set.disjoint_left.mpr fun _ h k ↦ sub h (.inr k)
    let P := fun i ↦ (Q.line i).used
    let q := fun i ↦ (Q.line i).pos (Fin.last _)
    have start (i) : o i ∈ P i := ⟨0,Q.start i⟩
    have stop (i) : q i ∈ P i := ⟨_,rfl⟩
    have tied (i) : Shared.Traversal.whole G.tail G.head (P i) :=
      cylindricalGrids_aux_whole (Q.line i).walk.2
    have rim (i) : L.atV (o i) ∈ frontier D₁ := circ.2.1 ⟨i,rfl⟩
    apply cylindricalGrids_aux_links hd
    intro i
    let j := next d i
    have ne : i ≠ j := (Shared.Angular.distinct (m := d) (by omega) i).1
    have dis := Q.dis ne
    obtain ⟨Z,a⟩ := cylindricalGrids_aux_build L poly d₁ free₁ (rim i) (rim j)
      (fun e ↦ Set.disjoint_left.mp dis (start i) (e.symm ▸ start j : o i ∈ P j))
    obtain ⟨W,b⟩ := cylindricalGrids_aux_build L poly d₂ free₂ (x := q i) (y := q j) (Q.finish i) (Q.finish j)
      (fun e ↦ Set.disjoint_left.mp dis (stop i) (e.symm ▸ stop j : q i ∈ P j))
    obtain ⟨Y,curve,off,subY,clear,cond⟩ := cylindricalGrids_aux_barrier L (tied i) (tied j) dis a b
      (start i) (start j) (stop i) (stop j) apart free₁
    have along (k) (ik : i ≠ k) (jk : j ≠ k) (x) (hx : x ∈ P k) :=
      clear x (Set.disjoint_left.mp (Q.dis ik.symm) hx) (Set.disjoint_left.mp (Q.dis jk.symm) hx)
    obtain ⟨T,kt,dark⟩ := cylindricalGrids_aux_outside hd d₁ circ i a.arc a.poly a.inside off curve
      (fun k ik jk ↦ (along k ik jk _ (start k)).1)
    have zs : Z ⊆ R := cylindricalGrids_aux_subset cr (DrawingFacts.arc a.arc).2.2
      (fun _ h k ↦ avoid k (.inl (a.sub h))) (DrawingFacts.arc a.arc).1 (outer (rim i))
    have ws : W ⊆ S := cylindricalGrids_aux_subset cs (DrawingFacts.arc b.arc).2.2
      (fun _ h k ↦ avoid k (.inr (b.sub h))) (DrawingFacts.arc b.arc).1 (inner (Q.finish i))
    obtain ⟨V,bridge⟩ := cylindricalGrids_aux_bridge L poly dis a b (start i) (start j) apart curve
      kt subY cond C cr zs (by
        rintro z hz (r|r)
        · exact diff (DrawingFacts.ring_same cr cs r (ws hz))
        exact (DrawingFacts.component cs).1 (ws hz) r)
    refine ⟨L.atV ⁻¹' T,V,?_,?_,bridge⟩
    · intro k hk x hx
      exact cylindricalGrids_aux_carry L kt (tied k) (along k hk.1 hk.2)
        (start k) (dark k hk.1 hk.2) x hx
    rintro A conn ai aj ⟨x,hx,h⟩ y hy
    exact cylindricalGrids_aux_carry L kt conn (fun w hw ↦ clear w (Set.disjoint_left.mp ai hw)
      (Set.disjoint_left.mp aj hw)) hx h y hy
  refine ⟨first,?_⟩
  intro a _ _ ht I F _ _ R H _ b inv J V space
  subst t
  obtain ⟨B,h,root⟩ := first
  exact cylindricalGrids_aux_minor h o root R H b inv J V space

end GroupOptimization.DeltaModularIP.Disk
end

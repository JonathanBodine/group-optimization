import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexBandSeparation
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexCompassesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {V E : Type} {G : PlaneWall.Graph V E} {K H : Wall G} {d : Point}

private theorem apexCompasses_aux_vertices (H : Wall G) (full : H.omitted = ∅) :
    H.vertices ⊆ ends G H.edges := by
  rintro _ (⟨u,hu,rfl⟩|h)
  · obtain ⟨l,hl,h⟩ := bricksInRectangles_aux_neighbor H.order hu
    obtain ⟨e,he,h'⟩ := apexCompasses_aux_incident H ⟨hl,by simp [full]⟩ h
    exact Set.mem_iUnion₂.mpr ⟨e,Set.mem_iUnion₂.mpr ⟨l,hl,he⟩,h'⟩
  exact h

private theorem apexCompasses_aux_shift (sub : Subwall K H d) {u : Point}
    (hu : u ∈ sites K.h) : d + u ∈ sites H.h := by
  obtain ⟨_,_,⟨j,hj⟩,dx,dy,_⟩ := sub
  simp only [sites,Set.mem_ofPred_eq,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at hu ⊢
  split_ifs at hu ⊢ <;> omega

private theorem apexCompasses_aux_link (sub : Subwall K H d) {l}
    (hl : l ∈ links K.h) : (d+l.1,d+l.2) ∈ links H.h \ H.omitted := by
  refine ⟨⟨apexCompasses_aux_shift sub hl.1,apexCompasses_aux_shift sub hl.2.1,?_⟩,
    (sub.2.2.2.2.2.2 l hl).1⟩
  rcases hl.2.2 with h | ⟨h,ho⟩
  · rw [h]; exact .inl (Prod.ext (Nat.add_assoc _ _ _).symm rfl)
  rw [h]
  refine .inr ⟨Prod.ext rfl (Nat.add_assoc _ _ _).symm,?_⟩
  obtain ⟨i,hi⟩ := sub.2.1
  obtain ⟨j,hj⟩ := sub.2.2.1
  simp only [Prod.fst_add,Prod.snd_add,Nat.odd_iff] at ho ⊢
  omega

private theorem apexCompasses_aux_paths (sub : Subwall K H d) {l}
    (hl : l ∈ links K.h) : K.path l = H.path (d+l.1,d+l.2) := by
  obtain ⟨_,len,_,eq⟩ := sub.2.2.2.2.2.2 l hl
  ext e
  constructor
  · rintro ⟨_,i,hi,rfl⟩
    exact ⟨apexCompasses_aux_link sub hl,i,hi.trans_eq len,(eq i hi).symm⟩
  rintro ⟨_,i,hi,rfl⟩
  exact ⟨⟨hl,by simp [sub.1]⟩,i,hi.trans_eq len.symm,eq i (hi.trans_eq len.symm)⟩

private theorem apexCompasses_aux_subset (sub : Subwall K H d) :
    K.edges ⊆ H.edges ∧ K.vertices ⊆ H.vertices := by
  have le : K.edges ⊆ H.edges := by
    intro e he
    obtain ⟨l,hl,h⟩ := Set.mem_iUnion₂.mp he
    rw [apexCompasses_aux_paths sub hl] at h
    exact Set.mem_iUnion₂.mpr ⟨_,h.1.1,h⟩
  refine ⟨le,fun v hv ↦ .inr ?_⟩
  obtain ⟨e,he,h⟩ := Set.mem_iUnion₂.mp (apexCompasses_aux_vertices K sub.1 hv)
  exact Set.mem_iUnion₂.mpr ⟨e,le he,h⟩

private theorem apexCompasses_aux_pull (sub : Subwall K H d) {u : Point}
    (inside : 2 < u.1 ∧ u.1+1 < 2*K.h ∧ 1 < u.2 ∧ u.2 < K.h)
    {l : Point × Point} (hl : l ∈ links H.h) (side : d+u = l.1 ∨ d+u = l.2) :
    ∃ m ∈ links K.h, l = (d+m.1,d+m.2) := by
  let a := l.1-d
  let b := l.2-d
  have near (w : Point) (endpt : w = l.1 ∨ w = l.2) :
      d + (w-d) = w ∧ w-d ∈ sites K.h := by
    have adj := hl.2.2
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      sites,Set.mem_ofPred_eq,ne_eq] at adj side endpt ⊢
    split_ifs <;> omega
  obtain ⟨ha,sa⟩ := near _ (.inl rfl)
  obtain ⟨hb,sb⟩ := near _ (.inr rfl)
  refine ⟨(a,b),⟨sa,sb,?_⟩,Prod.ext ha.symm hb.symm⟩
  have adj := hl.2.2
  obtain ⟨i,hi⟩ := sub.2.1
  obtain ⟨j,hj⟩ := sub.2.2.1
  simp only [a,b,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Nat.odd_iff] at adj ha hb ⊢
  omega

private theorem apexCompasses_aux_stays (sub : Subwall K H d) (hh : 3 ≤ K.h)
    {v} (hv : v ∈ K.vertices \ K.perimeter) {e} (he : e ∈ H.edges)
    (ev : v ∈ Set.range (G e)) : e ∈ K.edges := by
  obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨i,hi,ie⟩ := brickIncidences_aux_step H hp ev
  have finish {m} (hm : m ∈ links K.h) (eq : l = (d+m.1,d+m.2)) : e ∈ K.edges := by
    refine Set.mem_iUnion₂.mpr ⟨m,hm,?_⟩
    rw [apexCompasses_aux_paths sub hm,← eq]
    exact hp
  have original {u} (hu : u ∈ sites K.h) (eq : K.vertex u = v) : e ∈ K.edges := by
    have inside := apexCompasses_aux_interior K sub.1 hh hu (eq.symm ▸ hv.2)
    have atU := (sub.2.2.2.2.2.1 u hu).symm.trans (eq.trans ie.symm)
    have side : d+u = l.1 ∨ d+u = l.2 := by
      rcases (Nat.zero_le i).eq_or_lt with zero|pos
      · rw [← zero,H.start _ hp.1] at atU
        exact .inl (H.distinct (apexCompasses_aux_shift sub hu) hl.1 atU)
      rcases hi.eq_or_lt with last|lt
      · rw [last,H.finish _ hp.1] at atU
        exact .inr (H.distinct (apexCompasses_aux_shift sub hu) hl.2.1 atU)
      exact (H.fresh _ hp.1 i pos lt ⟨_,apexCompasses_aux_shift sub hu,atU⟩).elim
    obtain ⟨m,hm,eq⟩ := apexCompasses_aux_pull sub inside hl side
    exact finish hm eq
  rcases hv.1 with ⟨u,hu,eq⟩|endpt
  · exact original hu eq
  obtain ⟨f,hf,vf⟩ := Set.mem_iUnion₂.mp endpt
  obtain ⟨m,hm,hq⟩ := Set.mem_iUnion₂.mp hf
  obtain ⟨k,hk,ke⟩ := brickIncidences_aux_step K hq vf
  rcases (Nat.zero_le k).eq_or_lt with zero|pos
  · rw [← zero,K.start _ hq.1] at ke
    exact original hm.1 ke
  rcases hk.eq_or_lt with last|lt
  · rw [last,K.finish _ hq.1] at ke
    exact original hm.2.1 ke
  obtain ⟨_,len,atK,_⟩ := sub.2.2.2.2.2.2 m hm
  have valid := apexCompasses_aux_link sub hm
  have lt' := lt.trans_eq len
  have eq := (atK k lt.le).symm.trans (ke.trans ie.symm)
  rcases (Nat.zero_le i).eq_or_lt with zero|pos'
  · rw [← zero,H.start _ hp.1] at eq
    exact (H.fresh _ valid k pos lt' ⟨_,hl.1,eq.symm⟩).elim
  rcases hi.eq_or_lt with last|inside
  · rw [last,H.finish _ hp.1] at eq
    exact (H.fresh _ valid k pos lt' ⟨_,hl.2.1,eq.symm⟩).elim
  have pair : (l,i) = ((d+m.1,d+m.2),k) := H.privateVertices
    (x₁ := (l,i)) (x₂ := ((d+m.1,d+m.2),k)) ⟨hp.1,pos',inside⟩ ⟨valid,pos,lt'⟩ eq.symm
  exact finish hm (congrArg Prod.fst pair)

variable {S T : Set E} {B D : Set V} {x y : V}

private theorem apexCompasses_aux_mono (path : Joined G S B x y) (s : S ⊆ T) (b : B ⊆ D) :
    Joined G T D x y := by
  apply apexCompasses_aux_walk path (Joined G T D x) ⟨b path.1,b path.1,.refl⟩
  intro u v _ hu hv e he c a d p
  exact ⟨p.1,b hv,p.2.2.tail ⟨b hu,b hv,e,s he,c,a,d⟩⟩

private theorem apexCompasses_aux_confine (sub : Subwall K H d) (hh : 3 ≤ K.h)
    (div : Dividing K H S) : K.compass S ∩ H.vertices ⊆ K.vertices := by
  rintro y ⟨rim|⟨x,hx,route⟩,hy⟩
  · exact apexCompasses_aux_rim K rim
  let P (v) := v ∈ K.vertices ∨ (v ∉ H.vertices ∧
    ∃ w ∈ K.vertices \ K.perimeter, Joined G (S \ H.edges) (H.verticesᶜ ∪ {w}) w v)
  suffices P y from this.resolve_right (fun h ↦ h.1 hy)
  apply apexCompasses_aux_walk route P (.inl hx.1)
  intro u v _ hu hv e he b a c prev
  by_cases onWall : e ∈ H.edges
  · have wall : u ∈ H.vertices := .inr (Set.mem_iUnion₂.mpr ⟨e,onWall,b,a⟩)
    have core := prev.resolve_right (fun h ↦ h.1 wall)
    have stays := apexCompasses_aux_stays sub hh ⟨core,hu⟩ onWall ⟨b,a⟩
    exact .inl (.inr (Set.mem_iUnion₂.mpr ⟨e,stays,!b,c⟩))
  have witness : ∃ w ∈ K.vertices \ K.perimeter,
      Joined G (S \ H.edges) (H.verticesᶜ ∪ {w}) w u := by
    rcases prev with core|⟨_,h⟩
    · exact ⟨u,⟨core,hu⟩,.inr rfl,.inr rfl,.refl⟩
    exact h
  obtain ⟨w,hw,p⟩ := witness
  by_cases hit : v ∈ H.vertices
  · left
    by_contra off
    apply div w hw v ⟨hit,off⟩
    have t := apexCompasses_aux_mono p Set.Subset.rfl
      (show H.verticesᶜ ∪ {w} ⊆ H.verticesᶜ ∪ {w,v} by grind)
    exact ⟨t.1,.inr (.inr rfl),t.2.2.tail ⟨t.2.1,.inr (.inr rfl),e,⟨he,onWall⟩,b,a,c⟩⟩
  exact .inr ⟨hit,w,hw,p.1,.inl hit,p.2.2.tail ⟨p.2.1,.inl hit,e,⟨he,onWall⟩,b,a,c⟩⟩

private theorem apexCompasses_aux_separate {L : Wall G} (dis : Disjoint K.vertices L.vertices)
    (k : K.vertices ⊆ H.vertices) (l : L.vertices ⊆ H.vertices)
    (ck : K.compass S ∩ H.vertices ⊆ K.vertices)
    (cl : L.compass S ∩ H.vertices ⊆ L.vertices) : Disjoint (K.compass S) (L.compass S) := by
  have miss : Disjoint K.vertices (L.compass S) :=
    Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp dis a (cl ⟨b,k a⟩)
  have off {v} (h : v ∈ K.compass S) : v ∉ L.perimeter := by
    intro hv
    have mem := apexCompasses_aux_rim L hv
    exact Set.disjoint_left.mp dis (ck ⟨h,l mem⟩) mem
  apply Set.disjoint_left.mpr
  intro v hv
  rcases hv with h|⟨x,hx,p⟩
  · exact Set.disjoint_left.mp miss (apexCompasses_aux_rim K h)
  apply apexCompasses_aux_walk p (fun v ↦ v ∉ L.compass S) (Set.disjoint_left.mp miss hx.1)
  intro a b q ha hb e he i ae be no hit
  have aK : a ∈ K.compass S := .inr ⟨x,hx,q⟩
  have bK := apexCompasses_aux_extend aK ha hb he ae be
  exact no (apexCompasses_aux_extend hit (off bK) (off aK) he be (by simpa using ae))

private theorem apexCompasses_aux_shrink (K : Wall G) (sub : S ⊆ T) :
    K.compass S ⊆ K.compass T ∧ (K.Flat T → K.Flat S) := by
  have inc : K.compass S ⊆ K.compass T := by
    rintro _ (h|⟨u,hu,p⟩)
    · exact .inl h
    exact .inr ⟨u,hu,apexCompasses_aux_mono p sub Set.Subset.rfl⟩
  refine ⟨inc,?_⟩
  rintro flat ⟨D,hd,B,hb,dis,p,q⟩
  exact flat ⟨D,hd.trans inc,B,hb.trans inc,dis,apexCompasses_aux_mono p sub Set.Subset.rfl,
    apexCompasses_aux_mono q sub Set.Subset.rfl⟩

variable {p b α p' : ℕ} {A : Central p b α} {P : Pieces A} {Z : Supports P p'} (F : FlatWalls Z)

private theorem apexCompasses_aux_travel
    (nc : NoCut Z.Γ (P.supportEdges F.bandA)) {x y : Z.W}
    (hx : x ∈ F.bandVertices) (hy : y ∈ F.bandVertices) :
    Joined Z.Γ F.remaining F.bandVertices x y := by
  let B := ends Z.Γ (P.supportEdges F.bandA)
  have path : Joined Z.Γ (P.supportEdges F.bandA) F.bandVertices x y := by
    rcases (B ∩ F.X).eq_empty_or_nonempty with empty|⟨v,hv⟩
    · have eq : F.bandVertices = B :=
        Set.Subset.antisymm Set.sdiff_subset (fun x hx ↦ ⟨hx,fun h ↦
          (show x ∈ (∅ : Set Z.W) from empty.subset ⟨hx,h⟩)⟩)
      rw [eq]
      exact nc.1.2 _ hx.1 _ hy.1
    have single : (B ∩ F.X).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp F.few
    have eq : F.bandVertices = B \ {v} := by
      ext u
      exact ⟨fun h ↦ ⟨h.1,fun e ↦ h.2 ((show u = v from e).symm ▸ hv.2)⟩,
        fun h ↦ ⟨h.1,fun e ↦ h.2 (single ⟨h.1,e⟩ hv)⟩⟩
    rw [eq] at hx hy ⊢
    exact nc.2 _ hv.1 _ hx _ hy
  apply apexCompasses_aux_walk path (Joined Z.Γ F.remaining F.bandVertices x) ⟨hx,hx,.refl⟩
  intro u v _ hu hv e _ c a d q
  refine ⟨hx,hv,q.2.2.tail ⟨hu,hv,e,⟨trivial,?_⟩,c,a,d⟩⟩
  rintro _ ⟨k,rfl⟩
  rcases show k = c ∨ k = !c by cases k <;> cases c <;> simp with rfl|rfl
  · rw [a]; exact hu.2
  rw [d]; exact hv.2

private theorem apexCompasses_aux_miss
    (nc : NoCut Z.Γ (P.supportEdges F.bandA))
    (few : (ends Z.Γ (P.supportEdges F.bandA) ∩ ends Z.Γ (P.supportEdges (diskB A.Hc.h))).ncard ≤ 1)
    (dis : Pairwise fun j k ↦ Disjoint (F.plus j) (F.plus k)) :
    ∃ j, Disjoint (F.plus j) F.bandVertices := by
  have rim (i) : (F.H i).perimeter ⊆ ends Z.Γ (P.supportEdges (diskB A.Hc.h)) := by
    intro v hv
    obtain ⟨d,sub⟩ := (F.sub i).2
    obtain ⟨e,he,h⟩ := Set.mem_iUnion₂.mp hv
    exact Set.mem_iUnion₂.mpr ⟨_,F.disk ((apexCompasses_aux_subset sub).1 he.1),h⟩
  have one := Set.ncard_le_one_iff_subsingleton.mp few
  by_contra! bad
  have hit (i) := Set.not_disjoint_iff_nonempty_inter.mp (bad i)
  have touch (i j : Fin 4) (ne : i ≠ j) : ∃ x ∈ F.bandVertices, x ∈ (F.H i).perimeter := by
    by_contra! off
    obtain ⟨x,hx,hx'⟩ := hit i
    obtain ⟨y,hy,hy'⟩ := hit j
    apply Set.disjoint_left.mp (dis ne) _ hy
    apply apexCompasses_aux_walk (apexCompasses_aux_travel F nc hx' hy') (fun z ↦ z ∈ F.plus i) hx
    intro u v _ hu hv e he c a d h
    exact apexCompasses_aux_extend h (off _ hu) (off _ hv) (.inl he) a d
  obtain ⟨x,hx,r₀⟩ := touch 0 1 (by decide)
  obtain ⟨y,hy,r₁⟩ := touch 1 0 (by decide)
  obtain rfl : x = y := one ⟨hx.1,rim 0 r₀⟩ ⟨hy.1,rim 1 r₁⟩
  exact Set.disjoint_left.mp (dis (show (0:Fin 4) ≠ 1 by decide)) (.inl r₀) (.inl r₁)

private theorem apexCompasses_aux_inner (j : Fin 4) (miss : Disjoint (F.plus j) F.bandVertices)
    (route : P.family \ P.regionPieces F.bandA ⊆ P.inner F.bandA ∪ P.outer F.bandA)
    (disk : P.regionPieces (diskB A.Hc.h) ⊆ P.inner F.bandA)
    (sep : ends Z.Γ (P.exposed (P.inner F.bandA)) ∩ ends Z.Γ (P.exposed (P.outer F.bandA))
      ⊆ ends Z.Γ (P.supportEdges F.bandA)) :
    let D := (F.H j).compass F.remaining
    D ⊆ F.Vin ∧ ∀ e, (Set.range (Z.Γ e) ∩ D).Nonempty → e ∈ P.exposed (P.inner F.bandA) := by
  intro D
  let I := P.exposed (P.inner F.bandA)
  let B := ends Z.Γ (P.supportEdges F.bandA)
  have incident (v) (hv : v ∈ F.Vin) (e) (he : v ∈ Set.range (Z.Γ e)) : e ∈ I := by
    have off : P.piece e ∉ P.regionPieces F.bandA := fun h ↦
      hv.2 (Set.mem_iUnion₂.mpr ⟨e,h,he⟩)
    exact (route ⟨apexRankTransfer_aux_member P e,off⟩).resolve_right
      (fun out ↦ hv.2 (sep ⟨hv.1,Set.mem_iUnion₂.mpr ⟨e,out,he⟩⟩))
  have clear {v} (h : v ∈ D) (ok : v ∉ F.X) : v ∉ B :=
    fun hv ↦ Set.disjoint_left.mp miss
      ((apexCompasses_aux_shrink (F.H j) Set.subset_union_left).1 h) ⟨hv,ok⟩
  obtain ⟨d,sub⟩ := (F.sub j).2
  have init {v} (h : v ∈ D) (hv : v ∈ (F.H j).vertices) : v ∈ F.Vin := by
    obtain ⟨e,he,mem⟩ := Set.mem_iUnion₂.mp (apexCompasses_aux_vertices _ sub.1 hv)
    exact ⟨Set.mem_iUnion₂.mpr ⟨e,disk (F.disk ((apexCompasses_aux_subset sub).1 he)),mem⟩,
      clear h (Set.disjoint_left.mp (F.avoids j) hv)⟩
  have inside : D ⊆ F.Vin := by
    rintro v (h|⟨x,hx,path⟩)
    · exact init (.inl h) (apexCompasses_aux_rim _ h)
    apply apexCompasses_aux_walk path (fun u ↦ u ∈ F.Vin)
      (init (.inr ⟨x,hx,hx.2,hx.2,.refl⟩) hx.1)
    intro u w q hu hw e he c a b prev
    have inD : w ∈ D := .inr ⟨x,hx,hx.2,hw,q.2.2.tail ⟨hu,hw,e,he,c,a,b⟩⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨e,incident u prev e ⟨c,a⟩,!c,b⟩,clear inD (he.2 ⟨!c,b⟩)⟩
  exact ⟨inside,by rintro e ⟨v,hv,h⟩; exact incident v (inside h) e hv⟩

variable {U L : Type} {Γ : Disk.Graph U L} (R : apexCompasses_aux_copy G D T Γ)

private theorem apexCompasses_aux_view {I J : Type} (G' : PlaneWall.Graph I J)
    {Γ' : Disk.Graph U L} (v : I → U) (e : J → L) (iv : Injective v) (ie : Injective e)
    (tail : ∀ j, Γ'.tail (e j) = v (G' j false)) (head : ∀ j, Γ'.head (e j) = v (G' j true))
    (ne : ∀ j, G' j false ≠ G' j true)
    (A : Disk.Drawing Γ') (sub : A.image ⊆ liftPlane (Metric.closedBall 0 1)) :
    ∃ w : I → ℂ, (∀ i, (w i : Sphere) = A.atV (v i)) ∧
      TopDrawing G' w (fun j ↦ (fun z : ℂ ↦ (z : Sphere)) ⁻¹' A.edge (e j)) ∧
      Set.range w ⊆ Metric.closedBall 0 1 := by
  have mem (i) : A.atV (v i) ∈ liftPlane (Metric.closedBall 0 1) := sub (.inl ⟨_,rfl⟩)
  choose w hw eq using mem
  dsimp only at eq
  let C := fun j ↦ (fun z : ℂ ↦ (z : Sphere)) ⁻¹' A.edge (e j)
  have shape (j) : Disk.Arc (A.edge (e j)) (w (G' j false)) (w (G' j true)) := by
    have h := A.shape (e j)
    rw [tail,head,ite_eq_right (iv.ne (ne j))] at h
    rwa [eq,eq]
  have vertices (j i) : w i ∈ C j ↔ i ∈ Set.range (G' j) := by
    change (w i : Sphere) ∈ A.edge (e j) ↔ _
    constructor
    · intro hz
      rw [eq] at hz
      have h := A.vertices (e j) (v i) hz
      rw [tail,head] at h
      exact h.elim (fun a ↦ ⟨false,(iv a).symm⟩) (fun a ↦ ⟨true,(iv a).symm⟩)
    obtain ⟨f,h₀,h₁⟩ := shape j
    rintro ⟨(_|_),rfl⟩
    · exact h₀ ▸ (f 0).property
    exact h₁ ▸ (f 1).property
  refine ⟨w,eq,⟨⟨?_,vertices,?_⟩,?_⟩,by rintro _ ⟨i,rfl⟩; exact hw i⟩
  · intro i j h
    exact iv (A.atV.injective ((eq i).symm.trans
      ((congrArg (fun z : ℂ ↦ (z : Sphere)) h).trans (eq j))))
  · intro j k hjk z hz
    obtain ⟨u,hu⟩ := A.intersections _ _ (ie.ne hjk) (show (z : Sphere) ∈ _ from hz)
    have h := A.vertices (e j) u (hu.symm ▸ (show (z : Sphere) ∈ A.edge (e j) from hz.1))
    rw [tail,head] at h
    obtain ⟨i,hi⟩ : ∃ i, v i = u := h.elim (fun he ↦ ⟨_,he.symm⟩) (fun he ↦ ⟨_,he.symm⟩)
    have wi : w i = z := OnePoint.coe_injective ((eq i).trans ((congrArg A.atV hi).trans hu))
    subst z
    exact ⟨i,⟨(vertices j i).mp hz.1,(vertices k i).mp hz.2⟩,rfl⟩
  intro j
  rw [ite_eq_right (ne j)]
  apply apexCompasses_aux_arc (shape j)
  intro z hz
  obtain ⟨w,_,he⟩ := sub (show z ∈ A.image from .inr (Set.mem_iUnion.mpr ⟨_,hz⟩))
  exact ⟨w,he⟩

private theorem apexCompasses_aux_drawing {I : Type} (N : I → Set U) (c : Fin 4 → U)
    (hc : ∀ j, c j ∈ ⋃ i, N i)
    (A : Disk.Drawing (Disk.incidence N))
    (sub : A.image ⊆ liftPlane (Metric.closedBall 0 1))
    (circ : Disk.Circular (liftPlane (Metric.sphere 0 1)) (fun i ↦ A.atV (.inr ⟨c i,hc i⟩))) :
    RuralDrawing (fun i ↦ R.v '' N i) (R.v ∘ c) := by
  let M := fun i ↦ R.v '' N i
  let nodes := ⋃ i, M i
  have lift (z : nodes) : ∃ u : ↥(⋃ i, N i), R.v u.val = z.val := by
    obtain ⟨i,u,hu,h⟩ := Set.mem_iUnion.mp z.property
    exact ⟨⟨u,Set.mem_iUnion.mpr ⟨i,hu⟩⟩,h⟩
  choose f hf using lift
  have fi : Injective f := fun a b h ↦
    Subtype.ext ((hf a).symm.trans ((congrArg (fun u ↦ R.v u.val) h).trans (hf b)))
  let v : I ⊕ ↥nodes → I ⊕ ↥(⋃ i, N i) := Sum.map id f
  let J := {z : I × ↥nodes // z.2.val ∈ M z.1}
  have map (a : J) : (f a.val.2).val ∈ N a.val.1 := by
    obtain ⟨u,hu,h⟩ := a.property
    rwa [R.vinj ((hf _).trans h.symm)]
  let e : J → {p : I × U // p.2 ∈ N p.1} := fun a ↦ ⟨(a.val.1,(f a.val.2).val),map a⟩
  let G' : PlaneWall.Graph (I ⊕ ↥nodes) J :=
    fun z b ↦ if b then Sum.inr z.val.2 else Sum.inl z.val.1
  have iv : Injective v := by
    rintro (a|a) (b|b) h <;> simp [v,fi.eq_iff] at h ⊢ <;> assumption
  have ie : Injective e := by
    intro a b h
    have eq : (a.val.1,(f a.val.2).val) = (b.val.1,(f b.val.2).val) := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Prod.mk.inj eq).1 (fi (Subtype.ext (Prod.mk.inj eq).2)))
  obtain ⟨w,eq,draw,ball⟩ := apexCompasses_aux_view G' v e iv ie
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by intro j; simp [G']) A sub
  have corners (j) : (R.v ∘ c) j ∈ nodes := by
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp (hc j)
    exact Set.mem_iUnion.mpr ⟨i,c j,h,rfl⟩
  refine ⟨corners,w,_,draw,ball,?_,?_⟩
  · intro j z hz
    obtain ⟨u,hu,h⟩ := sub (show (z : Sphere) ∈ A.image from
      .inr (Set.mem_iUnion.mpr ⟨e j,hz⟩))
    exact OnePoint.coe_injective h ▸ hu
  apply apexCompasses_aux_circle
  have he (i) : (w (Sum.inr ⟨_,corners i⟩) : Sphere) = A.atV (.inr ⟨c i,hc i⟩) := by
    rw [eq]
    exact congrArg A.atV (congrArg Sum.inr (Subtype.ext (R.vinj (hf ⟨_,corners i⟩))))
  rwa [funext he]

private theorem apexCompasses_aux_lists {c : Fin 4 → U} {Z : Disk.Flaps U L}
    (div : Disk.division Γ c Z) :
    ∃ F : Fin Z.count → Flap G, (∀ i, (F i).vertices = R.v '' Z.verts i) ∧
      (∀ i, (F i).edges = R.e '' Z.edges i) ∧
      ∀ i, (F i).nodes T (R.v ∘ c) = R.v '' Z.nodes Γ c i := by
  have inc (i) : ends G (R.e '' Z.edges i) ⊆ R.v '' Z.verts i := by
    intro z hz
    obtain ⟨_,⟨e,he,rfl⟩,b,rfl⟩ := Set.mem_iUnion₂.mp hz
    have h := (div.2.2.2.2.2 i).1 he
    cases b
    · exact ⟨_,h.1,(R.tail e).symm⟩
    exact ⟨_,h.2,(R.head e).symm⟩
  refine ⟨fun i ↦ ⟨_,_,inc i⟩,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  intro i
  have other : ends G (T \ (R.e '' Z.edges i)) =
      R.v '' (Γ.tail '' (Z.edges i)ᶜ ∪ Γ.head '' (Z.edges i)ᶜ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨e,⟨he,off⟩,b,rfl⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨w,rfl⟩ := R.edges.symm.subset he
      have no : w ∈ (Z.edges i)ᶜ := fun h ↦ off ⟨w,h,rfl⟩
      cases b
      · exact ⟨_,.inl ⟨w,no,rfl⟩,(R.tail w).symm⟩
      exact ⟨_,.inr ⟨w,no,rfl⟩,(R.head w).symm⟩
    have hit (w) (hw : w ∈ (Z.edges i)ᶜ) : R.e w ∈ T \ (R.e '' Z.edges i) :=
      ⟨R.edges.subset ⟨_,rfl⟩,by rintro ⟨x,hx,h⟩; exact hw (R.einj h ▸ hx)⟩
    rintro ⟨_,⟨w,hw,rfl⟩|⟨w,hw,rfl⟩,rfl⟩
    · exact Set.mem_iUnion₂.mpr ⟨_,hit w hw,false,R.tail _⟩
    exact Set.mem_iUnion₂.mpr ⟨_,hit w hw,true,R.head _⟩
  simp only [Flap.nodes,Disk.Flaps.nodes,other,Set.range_comp,Set.union_assoc,
    Set.image_inter R.vinj,Set.image_union]

private theorem apexCompasses_aux_flapPath (Q : Disk.Path Γ)
    {a b : U} (ends : Q.between a b) {N W : Set U} {J : Set L}
    (ha : a ∈ W) (edges : Set.range Q.e ⊆ J) (inc : J ⊆ Γ.induced W)
    (off : Disjoint Q.internal N) :
    Joined G (R.e '' J) (R.v '' W \ (R.v '' N \ {R.v a,R.v b})) (R.v a) (R.v b) := by
  have subset (i) : Q.v i ∈ W := by
    cases i using Fin.cases with
    | zero => rwa [ends.1]
    | succ i =>
      have h := inc (edges ⟨i,rfl⟩)
      rcases Q.step i with ⟨_,e⟩ | ⟨e,_⟩
      · exact e ▸ h.2
      exact e ▸ h.1
  refine apexCompasses_aux_path R Q ends (fun i ↦ ⟨_,edges ⟨i,rfl⟩,rfl⟩)
    (fun i ↦ ⟨⟨_,subset i,rfl⟩,?_⟩)
  rintro ⟨⟨z,hz,eq⟩,no⟩
  apply Set.disjoint_left.mp off _ hz
  rw [R.vinj eq]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [ends.1,ends.2]
  rintro (h|h)
  · exact no (.inl (congrArg R.v h))
  exact no (.inr (congrArg R.v h))

private theorem apexCompasses_aux_division {c : Fin 4 → U} {Z : Disk.Flaps U L}
    (rural : Disk.rural Γ c Z) : Rural G D T (R.v ∘ c) := by
  obtain ⟨div,live,A,sub,circ⟩ := rural
  obtain ⟨F,verts,edges,nodes⟩ := apexCompasses_aux_lists R div
  obtain ⟨vs,es,apart,inj,both,each⟩ := div
  let N := Z.nodes Γ c
  refine ⟨Fin Z.count,inferInstance,F,?_,?_,?_,?_,?_⟩
  · simp only [verts,← Set.image_iUnion,vs,Set.image_univ,R.vertices]
  · simp only [edges,← Set.image_iUnion,es,Set.image_univ,R.edges]
  · intro i j ne
    simp only [verts,edges,nodes]
    refine ⟨Set.disjoint_image_of_injective R.einj (apart ne),?_,?_⟩
    · rw [← Set.image_inter R.vinj,both i j ne,Set.image_inter R.vinj]
    exact fun h ↦ ne (inj (Set.image_injective.mpr R.vinj h))
  · intro i
    obtain ⟨inc,card,non,⟨paths,dis,ep⟩,internal⟩ := each i
    dsimp only [Flap.Paths]
    rw [nodes i]
    simp only [verts,edges]
    refine ⟨(Set.ncard_image_of_injective _ R.vinj).le.trans card,?_,?_,?_⟩
    · rcases non with he|⟨u,hu,h⟩
      · exact .inl (he.image _)
      refine .inr ⟨_,⟨u,hu,rfl⟩,?_⟩
      rintro j ne ⟨v,hv,eq⟩
      exact h j ne.symm (R.vinj eq ▸ hv)
    · have lift (u : ↥(R.v '' N i)) : ∃ v : N i, R.v v.val = u.val := by
        obtain ⟨w,hw,h⟩ := u.property
        exact ⟨⟨w,hw⟩,h⟩
      choose f hf using lift
      have fi : Injective f := fun u v eq ↦
        Subtype.ext ((hf u).symm.trans ((congrArg (fun z ↦ R.v z.val) eq).trans (hf v)))
      refine ⟨fun u ↦ R.v '' Set.range (paths (f u)).v,
        fun _ _ ne ↦ Set.disjoint_image_of_injective R.vinj (dis (fi.ne ne)),?_⟩
      intro u
      obtain ⟨j,hj⟩ := ep (f u)
      refine ⟨(Set.image_subset_range _ _).trans R.vertices.subset,j,?_⟩
      have path := apexCompasses_aux_path R (paths (f u)) hj
        (fun k ↦ R.edges.subset ⟨_,rfl⟩) (B := R.v '' Set.range (paths (f u)).v)
        (fun k ↦ ⟨_,⟨k,rfl⟩,rfl⟩)
      rw [hf] at path
      exact path
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    obtain ⟨Q,hQ,subset,off⟩ := internal x hx y hy (fun e ↦ ne (congrArg R.v e))
    exact apexCompasses_aux_flapPath R Q hQ hx.1 subset inc off
  rw [funext nodes]
  exact apexCompasses_aux_drawing R N c live A sub circ

private theorem apexCompasses_aux_rural [Fintype V] [Fintype E] (K : Wall G)
    (full : K.omitted = ∅) {h : ℕ} (ord : K.h = h + 1) (even : 2 ≤ h ∧ Even h)
    (steps : K.edges ⊆ S) (flat : K.Flat S) :
    Rural G (K.compass S) (induced G S (K.compass S)) (K.vertex ∘ corners K.h) := by
  obtain ⟨_,_,_,R,W,c,Z,_,_,rural,_,eq⟩ := numberedCompass K full ord even steps flat
  rw [← eq]
  exact apexCompasses_aux_division R rural

end

/-- Theorem 8.14, Claim 10 (Compasses). Under the standing assumptions of
Step 12 each enlarged compass meets H' only on its subwall. The four are
disjoint and some miss the remaining band. For each such choice the smaller
compass is contained in the larger, is flat with a rural division, and has
only inner vertices and incident edges. -/
theorem apexCompasses (p b α p' : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A)
      (S : Supports P p') (F : FlatWalls S),
      (∀ j, F.plus j ∩ F.H'.vertices ⊆ (F.H j).vertices) ∧
      Pairwise (fun j k ↦ Disjoint (F.plus j) (F.plus k)) ∧
      (∃ j, Disjoint (F.plus j) F.bandVertices) ∧
      ∀ j, Disjoint (F.plus j) F.bandVertices →
        let H := F.H j
        let D := H.compass F.remaining
        let K := induced S.Γ F.remaining D
        D ⊆ F.plus j ∧ K ⊆ induced S.Γ (F.remaining ∪ F.H'.edges) (F.plus j) ∧
        H.Flat F.remaining ∧ Rural S.Γ D K (H.vertex ∘ corners H.h) ∧
        D ⊆ F.Vin ∧ ∀ e, (Set.range (S.Γ e) ∩ D).Nonempty → e ∈ P.exposed (P.inner F.bandA) := by
  by_cases ha : 1 ≤ α
  swap
  · exact Filter.Eventually.of_forall fun _ A ↦ False.elim (ha A.parameters.2.2)
  filter_upwards [apexRegionSupports p b α p',apexBandSeparation p b α p',
    apexRegionSupports_aux_bands α p' ha] with h supp band large
  intro A he P Z F
  subst h
  have confine (j) : F.plus j ∩ F.H'.vertices ⊆ (F.H j).vertices := by
    obtain ⟨ord,d,sub⟩ := F.sub j
    exact apexCompasses_aux_confine sub (by have := F.even.1; omega) (F.dividing j)
  have sub (j) : (F.H j).vertices ⊆ F.H'.vertices := by
    obtain ⟨d,s⟩ := (F.sub j).2
    exact (apexCompasses_aux_subset s).2
  have dis : Pairwise fun i j ↦ Disjoint (F.plus i) (F.plus j) :=
    fun i j ne ↦ apexCompasses_aux_separate (F.disjoint ne) (sub i) (sub j) (confine i) (confine j)
  obtain ⟨nc,_,sep⟩ := supp A rfl P Z
  have mem : F.bandA ∈ insert (diskB A.Hc.h) (bands A.Hc.h α p') := .inr F.chosen
  have few := (sep _ mem _ (Set.mem_insert _ _) (large _ F.chosen).2.1).2
  refine ⟨confine,dis,apexCompasses_aux_miss F (nc _ mem).2.2 few dis,?_⟩
  intro j miss
  obtain ⟨route,disk,_,_,split⟩ := band A rfl P Z F
  obtain ⟨ord,d,s⟩ := F.sub j
  have steps : (F.H j).edges ⊆ F.remaining := by
    intro e he
    exact ⟨trivial,fun _ hv ↦ Set.disjoint_left.mp (F.avoids j)
      (.inr (Set.mem_iUnion₂.mpr ⟨e,he,hv⟩))⟩
  have shr := apexCompasses_aux_shrink (F.H j)
    (show F.remaining ⊆ F.remaining ∪ F.H'.edges from Set.subset_union_left)
  have flat := shr.2 (F.flat j)
  exact ⟨shr.1,fun e he ↦ ⟨.inl he.1,he.2.trans shr.1⟩,flat,
    apexCompasses_aux_rural _ s.1 ord F.even steps flat,
    apexCompasses_aux_inner F j miss route disk split⟩

end GroupOptimization.DeltaModularIP
end

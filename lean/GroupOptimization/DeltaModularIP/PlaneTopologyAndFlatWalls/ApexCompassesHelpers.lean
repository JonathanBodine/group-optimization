import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickIncidencesHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.RuralDivisions
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {V E : Type} {G : PlaneWall.Graph V E} {K H : Wall G} {d : Point}

private theorem apexCompasses_aux_boundary {h : ℕ} (hh : 3 ≤ h) {u : Point} (hu : u ∈ sites h)
    (out : ¬ (2 < u.1 ∧ u.1+1 < 2*h ∧ 1 < u.2 ∧ u.2 < h)) :
    ∃ l ∈ links h, u ∈ ({l.1,l.2} : Set Point) ∧ ∃! b : Brick h, l ∈ brickLinks b := by
  rcases u with ⟨x,y⟩
  let i := if (x ≤ 2 ∧ (x = 1 ∨ y = 1 ∨ y = h)) ∨
    (x+1 = 2*h ∧ 1 < y ∧ y < h) then x else x-1
  let l := ((i,y),(i+1,y))
  have hl : l ∈ links h := by
    refine ⟨?_,?_,.inl rfl⟩ <;>
      simp only [l,i,sites,Set.mem_ofPred_eq,ne_eq,Prod.mk.injEq] at hu ⊢ <;>
      split_ifs at hu ⊢ <;> omega
  have rim : y = 1 ∨ y = h ∨ i = 1 ∨ i+1 = 2*h := by
    simp only [sites,Set.mem_ofPred_eq] at hu
    dsimp at out
    unfold i
    split <;> omega
  obtain ⟨b,hb⟩ := brickIncidences_aux_cover (by omega : 2 ≤ h) hl
  refine ⟨l,hl,?_,b,hb,?_⟩
  · simp only [sites,Set.mem_ofPred_eq] at hu
    change (x,y) = (i,y) ∨ (x,y) = (i+1,y)
    by_cases eq : x = i
    · exact .inl (Prod.ext eq rfl)
    right
    refine Prod.ext ?_ rfl
    change x = i+1
    unfold i at eq ⊢
    split_ifs at eq ⊢ <;> omega
  intro c hc
  have hc' := hc.2
  have hb' := hb.2
  simp only [l,brickSites,Set.mem_prod,Set.mem_Icc] at hc' hb'
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem apexCompasses_aux_incident (H : Wall G) {l : Point × Point}
    (hl : l ∈ links H.h \ H.omitted) {u : Point} (hu : u ∈ ({l.1,l.2} : Set Point)) :
    ∃ e ∈ H.path l, H.vertex u ∈ Set.range (G e) := by
  have pos := H.positive l hl
  rcases hu with rfl | h
  · obtain ⟨b,hb,_⟩ := H.incident _ hl 0 pos
    exact ⟨_,⟨hl,0,pos,rfl⟩,b,hb.trans (H.start _ hl)⟩
  obtain rfl : u = l.2 := h
  have last : H.length l - 1 < H.length l := by omega
  obtain ⟨b,_,hb⟩ := H.incident _ hl _ last
  rw [Nat.sub_add_cancel pos] at hb
  exact ⟨_,⟨hl,_,last,rfl⟩,!b,hb.trans (H.finish _ hl)⟩

theorem apexCompasses_aux_interior (K : Wall G) (full : K.omitted = ∅)
    (hh : 3 ≤ K.h) {u} (hu : u ∈ sites K.h) (off : K.vertex u ∉ K.perimeter) :
    2 < u.1 ∧ u.1+1 < 2*K.h ∧ 1 < u.2 ∧ u.2 < K.h := by
  by_contra out
  obtain ⟨l,hl,h,⟨b,hb,unique⟩⟩ := apexCompasses_aux_boundary hh hu out
  obtain ⟨e,he,h'⟩ := apexCompasses_aux_incident K ⟨hl,by simp [full]⟩ h
  apply off
  refine Set.mem_iUnion₂.mpr ⟨e,⟨Set.mem_iUnion₂.mpr ⟨l,hl,he⟩,b,
    Set.mem_iUnion₂.mpr ⟨l,hb,he⟩,?_⟩,h'⟩
  intro c hc
  obtain ⟨m,hm,hm',i,hi,eq⟩ := Set.mem_iUnion₂.mp hc
  obtain ⟨hl',j,hj,eq'⟩ := he
  have same : (m,i) = (l,j) := K.privateEdges (x₁ := (m,i)) (x₂ := (l,j))
    ⟨hm',hi⟩ ⟨hl',hj⟩ (eq.trans eq'.symm)
  have e : m = l := congrArg Prod.fst same
  subst m
  exact unique c hm

variable {S T : Set E} {B D : Set V} {x y : V}

theorem apexCompasses_aux_walk (path : Joined G S B x y) (P : V → Prop) (base : P x)
    (next : ∀ u v, Joined G S B x u → u ∈ B → v ∈ B →
      ∀ e ∈ S, ∀ b, G e b = u → G e (!b) = v → P u → P v) : P y := by
  obtain ⟨hx,_,path⟩ := path
  induction path with
  | refl => exact base
  | @tail u v walk step ih =>
    obtain ⟨hu,hv,e,he,b,a,c⟩ := step
    exact next u v ⟨hx,hu,walk⟩ hu hv e he b a c (ih hu)

theorem apexCompasses_aux_rim (K : Wall G) : K.perimeter ⊆ K.vertices := by
  intro v hv
  obtain ⟨e,he,h⟩ := Set.mem_iUnion₂.mp hv
  exact .inr (Set.mem_iUnion₂.mpr ⟨e,he.1,h⟩)

theorem apexCompasses_aux_extend {u v} (hu : u ∈ K.compass S) (out : u ∉ K.perimeter)
    (off : v ∉ K.perimeter) {e} (he : e ∈ S) {b : Bool} (a : G e b = u) (c : G e (!b) = v) :
    v ∈ K.compass S := by
  obtain ⟨x,hx,p⟩ := hu.resolve_left out
  exact .inr ⟨x,hx,p.1,off,p.2.2.tail ⟨out,off,e,he,b,a,c⟩⟩

variable {p b α p' : ℕ} {A : Central p b α} {P : Pieces A} {Z : Supports P p'} (F : FlatWalls Z)

-- A finite numbering of the induced compass, keeping its original incidences.
structure apexCompasses_aux_copy (G : PlaneWall.Graph V E) (D : Set V) (T : Set E)
    {U L : Type} (Γ : Disk.Graph U L) where
  v : U → V
  e : L → E
  vinj : Injective v
  einj : Injective e
  vertices : Set.range v = D
  edges : Set.range e = T
  tail : ∀ i, G (e i) false = v (Γ.tail i)
  head : ∀ i, G (e i) true = v (Γ.head i)

theorem apexCompasses_aux_number [Fintype V] [Fintype E] (G : PlaneWall.Graph V E)
    (D : Set V) (T : Set E) (inc : ∀ e ∈ T, Set.range (G e) ⊆ D) :
    ∃ (u m : ℕ) (Γ : Disk.Graph (Fin u) (Fin m)), Nonempty (apexCompasses_aux_copy G D T Γ) := by
  let X := (Fintype.equivFin D).symm
  let Y := (Fintype.equivFin T).symm
  let f (i) (a) := X.symm ⟨G (Y i).val a,inc _ (Y i).property ⟨a,rfl⟩⟩
  refine ⟨_,_,⟨fun i ↦ f i false,fun i ↦ f i true⟩,
    ⟨Subtype.val ∘ X,Subtype.val ∘ Y,Subtype.val_injective.comp X.injective,
      Subtype.val_injective.comp Y.injective,?_,?_,?_,?_⟩⟩
  · rw [Set.range_comp,X.surjective.range_eq,Set.image_univ,Subtype.range_val]
  · rw [Set.range_comp,Y.surjective.range_eq,Set.image_univ,Subtype.range_val]
  · intro i; simp [f]
  intro i; simp [f]

variable {U L : Type} {Γ : Disk.Graph U L} (R : apexCompasses_aux_copy G D T Γ)

theorem apexCompasses_aux_map (i : L) {u v : U} (h : Γ.joins i u v) :
    ∃ b, G (R.e i) b = R.v u ∧ G (R.e i) (!b) = R.v v := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨false,(R.tail i).trans (congrArg R.v a),(R.head i).trans (congrArg R.v b)⟩
  exact ⟨true,(R.head i).trans (congrArg R.v b),(R.tail i).trans (congrArg R.v a)⟩

theorem apexCompasses_aux_path (Q : Disk.Path Γ) {a b : U} (ends : Q.between a b)
    (inc : ∀ i, R.e (Q.e i) ∈ S) (sub : ∀ i, R.v (Q.v i) ∈ B) :
    Joined G S B (R.v a) (R.v b) := by
  rw [← ends.1,← ends.2]
  suffices ∀ i, Joined G S B (R.v (Q.v 0)) (R.v (Q.v i)) from this _
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨sub _,sub _,.refl⟩
  | succ i ih =>
    obtain ⟨c,h,k⟩ := apexCompasses_aux_map R _ (Q.step i)
    exact ⟨sub _,sub _,ih.2.2.tail ⟨sub _,sub _,_,inc i,c,h,k⟩⟩

theorem apexCompasses_aux_pullPath {a b : U}
    (path : Joined G T B (R.v a) (R.v b)) (sub : B ⊆ D) :
    Γ.reaches (R.v ⁻¹' B) Set.univ a b := by
  let P := fun v ↦ ∀ w, R.v w = v → Γ.reaches (R.v ⁻¹' B) Set.univ a w
  suffices P (R.v b) from this _ rfl
  apply apexCompasses_aux_walk path P
  · rintro w he
    obtain rfl := R.vinj he
    exact ⟨path.1,path.1,.refl⟩
  intro u v _ hu hv e he c gu gv prev w hw
  obtain ⟨i,hi⟩ := R.vertices.symm.subset (sub hu)
  obtain ⟨j,rfl⟩ := R.edges.symm.subset he
  have q := prev i hi
  have inB : w ∈ R.v ⁻¹' B := show R.v w ∈ B from hw.symm ▸ hv
  refine ⟨q.1,inB,q.2.2.tail ⟨q.2.1,inB,j,trivial,?_⟩⟩
  cases c
  · exact .inl ⟨R.vinj ((R.tail j).symm.trans (gu.trans hi.symm)),
      R.vinj ((R.head j).symm.trans (gv.trans hw.symm))⟩
  exact .inr ⟨R.vinj ((R.tail j).symm.trans (gv.trans hw.symm)),
    R.vinj ((R.head j).symm.trans (gu.trans hi.symm))⟩

theorem apexCompasses_aux_arc {A : Set Sphere} {x y : ℂ}
    (h : Disk.Arc A x y) (sub : A ⊆ Set.range (fun z : ℂ ↦ (z : Sphere))) :
    TopArc ((fun z : ℂ ↦ (z : Sphere)) ⁻¹' A) x y := by
  obtain ⟨f,h₀,h₁⟩ := h
  let g := OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphOfSubsetRange sub
  have eq (i) : ((g.symm (f i)).val : Sphere) = (f i).val :=
    congrArg Subtype.val (g.apply_symm_apply (f i))
  exact ⟨f.trans g.symm,OnePoint.coe_injective ((eq 0).trans h₀),
    OnePoint.coe_injective ((eq 1).trans h₁)⟩

theorem apexCompasses_aux_circle {c : Fin 4 → ℂ}
    (h : Disk.Circular (liftPlane (Metric.sphere 0 1)) (fun i ↦ (c i : Sphere))) :
    Circular c := by
  obtain ⟨inj,_,d|⟨A,ha,cov,meet⟩⟩ := h
  · omega
  let f := fun z : ℂ ↦ (z : Sphere)
  have next : Disk.next 3 = (fun i : Fin 4 ↦ i+1) := by funext i; fin_cases i <;> rfl
  rw [next] at ha meet
  refine ⟨fun i j e ↦ inj (congrArg f e),fun i ↦ f ⁻¹' A i,fun i ↦
    apexCompasses_aux_arc (ha i) ?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,eq⟩ := cov.subset (Set.mem_iUnion.mpr ⟨i,hz⟩)
    exact ⟨w,eq⟩
  · rw [← Set.preimage_iUnion,cov]
    exact Set.preimage_image_eq _ OnePoint.coe_injective
  intro i j ne z hz
  have t := meet i j ne (show f z ∈ A i ∩ A j from hz)
  simpa only [f,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,OnePoint.coe_eq_coe] using t

theorem apexCompasses_aux_site {h : ℕ} (u : Disk.Point h) : u.val ∈ sites h := by
  simpa only [sites,Set.mem_ofPred_eq,Nat.even_iff] using u.property

def apexCompasses_aux_point {h : ℕ} (x : Point) (hx : x ∈ sites h) : Disk.Point h :=
  ⟨x,by simpa only [sites,Set.mem_ofPred_eq,Nat.even_iff] using hx⟩

def apexCompasses_aux_pair {h : ℕ} (e : Disk.WallEdge h) :=
  (e.val.1.val,e.val.2.val)

theorem apexCompasses_aux_linkMem {h : ℕ} (e : Disk.WallEdge h) :
    apexCompasses_aux_pair e ∈ links h :=
  ⟨apexCompasses_aux_site _,apexCompasses_aux_site _,e.property⟩

private theorem apexCompasses_aux_border {h : ℕ} (hh : 3 ≤ h) {l : Point × Point}
    (hl : l ∈ links h)
    (bd : (l.1.2 = l.2.2 ∧ (l.1.2 = 1 ∨ l.1.2 = h)) ∨ l.2.1 ≤ 2 ∨ 2*h ≤ l.1.1+1) :
    ∃! b : Brick h, l ∈ brickLinks b := by
  obtain ⟨b,hb⟩ := brickIncidences_aux_cover (by omega : 2 ≤ h) hl
  refine ⟨b,hb,fun c hc ↦ ?_⟩
  have hc' := hc.2
  have hb' := hb.2
  simp only [brickSites,Set.mem_prod,Set.mem_Icc] at hc' hb'
  obtain ⟨_,_,hl⟩ := hl
  rcases hl with eq|⟨eq,odd⟩ <;> rw [eq] at hc' hb' bd
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [Nat.odd_iff] at odd
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem apexCompasses_aux_ordered (K : Wall G) {l : Point × Point}
    (hl : l ∈ links K.h \ K.omitted) {i j : ℕ} (lt : i < j) (hj : j ≤ K.length l) :
    K.atStep l i ≠ K.atStep l j := by
  intro eq
  rcases Nat.eq_zero_or_pos i with rfl|hi <;> rcases hj.eq_or_lt with rfl'|hj
  · rw [rfl',K.start _ hl,K.finish _ hl] at eq
    have same := K.distinct hl.1.1 hl.1.2.1 eq
    rcases hl.1.2.2 with a|⟨a,_⟩ <;> rw [a] at same <;>
      have x := congrArg Prod.fst same <;> have y := congrArg Prod.snd same <;> omega
  · exact K.fresh l hl j lt hj ⟨_,hl.1.1,(K.start _ hl).symm.trans eq⟩
  · rw [rfl',K.finish _ hl] at eq
    exact K.fresh l hl i hi (by omega) ⟨_,hl.1.2.1,eq.symm⟩
  have both := K.privateVertices (x₁ := (l,i)) (x₂ := (l,j))
    ⟨hl,hi,lt.trans hj⟩ ⟨hl,by omega,hj⟩ eq
  exact lt.ne (congrArg Prod.snd both)

theorem apexCompasses_aux_route (K : Wall G) (vsub : K.vertices ⊆ D)
    (esub : K.edges ⊆ T) (l : Point × Point) (hl : l ∈ links K.h \ K.omitted) :
    ∃ Q : Disk.Path Γ, R.v (Q.v 0) = K.vertex l.1 ∧ R.v (Q.v (Fin.last _)) = K.vertex l.2 ∧
      (∀ x ∈ Q.internal, ∃ i, 0 < i ∧ i < K.length l ∧ R.v x = K.atStep l i) ∧
      (∀ i ≤ K.length l, ∃ x ∈ Set.range Q.v, R.v x = K.atStep l i) ∧
      ∀ y ∈ Set.range Q.e, R.e y ∈ K.path l := by
  have edge (i : Fin (K.length l)) : K.edge l i.val ∈ Set.range R.e :=
    R.edges.symm.subset (esub (Set.mem_iUnion₂.mpr ⟨l,hl.1,hl,i,i.isLt,rfl⟩))
  have vertex (i : Fin (K.length l + 1)) : K.atStep l i.val ∈ Set.range R.v := by
    apply R.vertices.symm.subset
    apply vsub
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with eq|lt
    · rw [eq,K.finish _ hl]
      exact .inl ⟨_,hl.1.2.1,rfl⟩
    obtain ⟨b,hb,_⟩ := K.incident l hl _ lt
    exact .inr (Set.mem_iUnion₂.mpr ⟨_,Set.mem_iUnion₂.mpr ⟨l,hl.1,hl,_,lt,rfl⟩,b,hb⟩)
  simp only [Set.mem_range] at edge vertex
  choose X hx using vertex
  choose Y hy using edge
  have xi : Injective X := by
    intro i j eq
    have same := (hx i).symm.trans ((congrArg R.v eq).trans (hx j))
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (apexCompasses_aux_ordered K hl lt (Nat.le_of_lt_succ j.isLt) same).elim
    · exact Fin.ext eq
    exact (apexCompasses_aux_ordered K hl gt (Nat.le_of_lt_succ i.isLt) same.symm).elim
  have yi : Injective Y := by
    intro i j eq
    have same := (hy i).symm.trans ((congrArg R.e eq).trans (hy j))
    exact Fin.ext (congrArg Prod.snd (K.privateEdges (x₁ := (l,i.val)) (x₂ := (l,j.val))
      ⟨hl,i.isLt⟩ ⟨hl,j.isLt⟩ same))
  have step (i : Fin (K.length l)) : Γ.joins (Y i) (X i.castSucc) (X i.succ) := by
    obtain ⟨b,a,c⟩ := K.incident l hl i i.isLt
    rw [← hy i] at a c
    cases b
    · exact .inl ⟨R.vinj ((R.tail _).symm.trans (a.trans (hx i.castSucc).symm)),
        R.vinj ((R.head _).symm.trans (c.trans (hx i.succ).symm))⟩
    exact .inr ⟨R.vinj ((R.tail _).symm.trans (c.trans (hx i.succ).symm)),
        R.vinj ((R.head _).symm.trans (a.trans (hx i.castSucc).symm))⟩
  refine ⟨⟨_,⟨X,xi⟩,⟨Y,yi⟩,step⟩,(hx 0).trans (K.start _ hl),
    (hx (Fin.last _)).trans (K.finish _ hl),?_,?_,?_⟩
  · rintro _ ⟨⟨i,rfl⟩,off⟩
    refine ⟨i.val,?_,?_,hx i⟩
    · exact Nat.pos_of_ne_zero fun he ↦ off (.inl (congrArg X (Fin.ext he)))
    exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      fun he ↦ off (.inr (congrArg X (Fin.ext he)))
  · exact fun i hi ↦ ⟨_,⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩,hx _⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨hl,i,i.isLt,(hy i).symm⟩

theorem apexCompasses_aux_uniqueBorder {h : ℕ} {l : PlaneWall.Point × PlaneWall.Point}
    (hl : l ∈ links h) (one : ∃! b : Brick h, l ∈ brickLinks b) :
    (l.1.2 = l.2.2 ∧ (l.1.2 = 1 ∨ l.1.2 = h)) ∨ l.2.1 ≤ 2 ∨ 2*h ≤ l.1.1+1 := by
  by_contra off
  have x := hl.1
  have y := hl.2.1
  simp only [sites,Set.mem_ofPred_eq] at x y
  have conflict (a b : Brick h) (ne : a ≠ b)
      (ha : l.1 ∈ brickSites a ∧ l.2 ∈ brickSites a)
      (hb : l.1 ∈ brickSites b ∧ l.2 ∈ brickSites b) : False :=
    ne (one.unique ⟨hl,ha⟩ ⟨hl,hb⟩)
  rcases hl.2.2 with eq|⟨eq,odd⟩
  · rw [eq] at y off
    simp only at y off
    have bot : l.1.2 ≠ 1 := fun e ↦ off (.inl ⟨trivial,.inl e⟩)
    have top : l.1.2 ≠ h := fun e ↦ off (.inl ⟨trivial,.inr e⟩)
    let j := l.1.2 - 1
    let i := l.1.2 - 2
    let c (r : ℕ) := (l.1.1 + r%2 - 2) / 2
    apply conflict (⟨j,by unfold j; omega⟩,⟨c j,by unfold c; omega⟩)
      (⟨i,by unfold i; omega⟩,⟨c i,by unfold c; omega⟩)
    · intro e
      have same : j = i := congrArg (fun b : Brick h ↦ b.1.val) e
      unfold i j at same
      omega
    all_goals
      simp only [eq,brickSites,Set.mem_prod,Set.mem_Icc,c,i,j]
      omega
  rw [eq] at y off
  simp only at y off
  rw [Nat.odd_iff] at odd
  let j := l.1.2-1
  let a := (l.1.1 + j%2 - 2)/2
  let b := (l.1.1 + j%2 - 4)/2
  apply conflict (⟨j,by unfold j; omega⟩,⟨a,by unfold a; omega⟩)
    (⟨j,by unfold j; omega⟩,⟨b,by unfold b; omega⟩)
  · intro e
    have same : a = b := congrArg (fun c : Brick h ↦ c.2.val) e
    unfold a b j at same
    omega
  all_goals
    simp only [eq,brickSites,Set.mem_prod,Set.mem_Icc,a,b,j]
    omega

theorem apexCompasses_aux_convert (K : Wall G) (full : K.omitted = ∅)
    (hh : 3 ≤ K.h) (vsub : K.vertices ⊆ D) (esub : K.edges ⊆ T) :
    ∃ W : Disk.Wall Γ K.h, W.omitted = ∅ ∧
      (∀ u, R.v (W.vertex u) = K.vertex u.val) ∧
      K.vertices ⊆ R.v '' W.vertices ∧ W.rim = R.v ⁻¹' K.perimeter := by
  have orig (u : Disk.Point K.h) : ∃ x, R.v x = K.vertex u.val :=
    R.vertices.symm.subset (vsub (.inl ⟨_,apexCompasses_aux_site u,rfl⟩))
  choose A ha using orig
  have ai : Injective A := by
    intro u v e
    exact Subtype.ext (K.distinct (apexCompasses_aux_site u) (apexCompasses_aux_site v)
      ((ha u).symm.trans ((congrArg R.v e).trans (ha v))))
  let J := (∅ : Set (Disk.WallEdge K.h))ᶜ
  let l (e : J) := apexCompasses_aux_pair e.val
  have li : Injective l := fun _ _ eq ↦ Subtype.ext (Subtype.ext
    (Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))))
  have valid (e : J) : l e ∈ links K.h \ K.omitted :=
    ⟨apexCompasses_aux_linkMem _,by simp [full]⟩
  choose Q start finish inn cover step using fun e : J ↦
    apexCompasses_aux_route R K vsub esub (l e) (valid e)
  have ends (e : J) : (Q e).between (A e.val.val.1) (A e.val.val.2) :=
    ⟨R.vinj ((start e).trans (ha _).symm),R.vinj ((finish e).trans (ha _).symm)⟩
  have fresh (e : J) : Disjoint (Q e).internal (Set.range A) := by
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨u,rfl⟩
    obtain ⟨i,hi,lt,eq⟩ := inn e _ hi
    exact K.fresh _ (valid e) _ hi lt ⟨_,apexCompasses_aux_site u,(ha u).symm.trans eq⟩
  have apart : Pairwise fun e f ↦ Disjoint (Q e).internal (Q f).internal := by
    intro e f ne
    apply Set.disjoint_left.mpr
    intro x he hf
    obtain ⟨i,hi,lt,a⟩ := inn e _ he
    obtain ⟨j,hj,lt',b⟩ := inn f _ hf
    exact ne (li (congrArg Prod.fst (K.privateVertices (x₁ := (l e,i)) (x₂ := (l f,j))
      ⟨valid e,hi,lt⟩ ⟨valid f,hj,lt'⟩ (a.symm.trans b))))
  have separate : Pairwise fun e f ↦ Disjoint (Set.range (Q e).e) (Set.range (Q f).e) := by
    intro e f ne
    apply Set.disjoint_left.mpr
    intro x he hf
    obtain ⟨_,i,lt,a⟩ := step e _ he
    obtain ⟨_,j,lt',b⟩ := step f _ hf
    exact ne (li (congrArg Prod.fst (K.privateEdges (x₁ := (l e,i)) (x₂ := (l f,j))
      ⟨valid e,lt⟩ ⟨valid f,lt'⟩ (a.trans b.symm))))
  let W : Disk.Wall Γ K.h := ⟨K.order,⟨A,ai⟩,∅,Q,ends,fresh,apart,separate⟩
  refine ⟨W,rfl,ha,?_,?_⟩
  · rintro _ (⟨u,hu,rfl⟩|hv)
    · exact ⟨_,.inl ⟨apexCompasses_aux_point u hu,rfl⟩,ha _⟩
    obtain ⟨a,he,hx⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨m,hm,hp⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨i,hi,rfl⟩ := brickIncidences_aux_step K hp hx
    let e : J := ⟨⟨(apexCompasses_aux_point m.1 hm.1,apexCompasses_aux_point m.2 hm.2.1),
      hm.2.2⟩,by simp [J]⟩
    obtain ⟨x,mem,eq⟩ := cover e i hi
    refine ⟨x,?_,eq⟩
    by_cases h : x ∈ ({(Q e).v 0,(Q e).v (Fin.last _)} : Set U)
    · rcases h with h|h
      · exact .inl ⟨_,((show x = _ from h).trans (ends e).1).symm⟩
      exact .inl ⟨_,((show x = _ from h).trans (ends e).2).symm⟩
    exact .inr (Set.mem_iUnion.mpr ⟨e,mem,h⟩)
  apply Set.Subset.antisymm
  · rintro x (⟨u,hu,rfl⟩|⟨e,hx,hd⟩)
    · change R.v (A u) ∈ K.perimeter
      rw [ha]
      by_contra off
      have mid := apexCompasses_aux_interior K full hh (apexCompasses_aux_site u) off
      change u.val.2 = 1 ∨ u.val.2 = K.h ∨ u.val.1 ≤ 2 ∨ 2*K.h ≤ u.val.1+1 at hu
      omega
    obtain ⟨i,_,hi,eq⟩ := inn e x hx
    obtain ⟨b,hb,unique⟩ := apexCompasses_aux_border hh (valid e).1 hd
    have path : K.edge (l e) i ∈ K.path (l e) := ⟨valid e,i,hi,rfl⟩
    obtain ⟨a,ha,_⟩ := K.incident _ (valid e) _ hi
    refine Set.mem_iUnion₂.mpr ⟨_,⟨Set.mem_iUnion₂.mpr ⟨_,(valid e).1,path⟩,b,
      Set.mem_iUnion₂.mpr ⟨_,hb,path⟩,?_⟩,a,ha.trans eq.symm⟩
    intro c hc
    obtain ⟨m,hm,hm',j,hj,eq'⟩ := Set.mem_iUnion₂.mp hc
    have same := K.privateEdges (x₁ := (m,j)) (x₂ := (l e,i)) ⟨hm',hj⟩ ⟨valid e,hi⟩ eq'
    apply unique
    rwa [← show m = l e from congrArg Prod.fst same]

  intro x hx
  obtain ⟨a,⟨he,one⟩,ev⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨m,hm,hp⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨i,hi,eq⟩ := brickIncidences_aux_step K hp ev
  have bd := apexCompasses_aux_uniqueBorder hm (by
    obtain ⟨b,hb,uniq⟩ := one
    obtain ⟨n,hn,ok,j,hj,ej⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨ok',k,hk,ek⟩ := hp
    have same : (m,k) = (n,j) := K.privateEdges (x₁ := (m,k)) (x₂ := (n,j))
      ⟨ok',hk⟩ ⟨ok,hj⟩ (ek.trans ej.symm)
    refine ⟨b,?_,fun c hc ↦ uniq c (Set.mem_iUnion₂.mpr ⟨m,hc,ok',k,hk,ek⟩)⟩
    rwa [show m = n from congrArg Prod.fst same])
  let e : J := ⟨⟨(apexCompasses_aux_point m.1 hm.1,apexCompasses_aux_point m.2 hm.2.1),
    hm.2.2⟩,by simp [J]⟩
  obtain ⟨w,hw,heq⟩ := cover e i hi
  obtain rfl := R.vinj (heq.trans eq)
  by_cases endpt : w ∈ ({(Q e).v 0,(Q e).v (Fin.last _)} : Set U)
  · have border (z : PlaneWall.Point) (hz : z = m.1 ∨ z = m.2) :
        z.2 = 1 ∨ z.2 = K.h ∨ z.1 ≤ 2 ∨ 2*K.h ≤ z.1+1 := by
      have step := hm.2.2
      simp only [Prod.ext_iff] at step hz
      omega
    rcases endpt with h|h
    · exact .inl ⟨e.val.val.1,border _ (.inl rfl),((show w = _ from h).trans (ends e).1).symm⟩
    exact .inl ⟨e.val.val.2,border _ (.inr rfl),((show w = _ from h).trans (ends e).2).symm⟩
  exact .inr ⟨e,⟨hw,endpt⟩,bd⟩

theorem apexCompasses_aux_all (K : Wall G)
    (R : apexCompasses_aux_copy G (K.compass S) (induced G S (K.compass S)) Γ)
    (W : Disk.Wall Γ K.h) (incl : K.vertices ⊆ R.v '' W.vertices)
    (rim : W.rim ⊆ R.v ⁻¹' K.perimeter) : W.compass Set.univ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : R.v y ∈ K.perimeter
  · obtain ⟨z,hz,eq⟩ := incl (apexCompasses_aux_rim K hy)
    obtain rfl := R.vinj eq
    by_cases h : z ∈ W.rim
    · exact .inl h
    exact .inr ⟨z,⟨hz,h⟩,h,h,.refl⟩
  obtain ⟨x,hx,p⟩ := (show R.v y ∈ K.compass S from
    R.vertices.subset ⟨y,rfl⟩).resolve_left hy
  obtain ⟨a,ha,rfl⟩ := incl hx.1
  let B := K.compass S \ K.perimeter
  have start : R.v a ∈ B := ⟨.inr ⟨_,hx,hx.2,hx.2,.refl⟩,hx.2⟩
  have path : Joined G (induced G S (K.compass S)) B (R.v a) (R.v y) := by
    apply apexCompasses_aux_walk p (Joined G (induced G S (K.compass S)) B (R.v a))
      ⟨start,start,.refl⟩
    intro u v _ hu hv e he c gu gv q
    have mem : v ∈ B := ⟨apexCompasses_aux_extend q.2.1.1 hu hv he gu gv,hv⟩
    refine ⟨start,mem,q.2.2.tail ⟨q.2.1,mem,e,⟨he,?_⟩,c,gu,gv⟩⟩
    rintro _ ⟨w,rfl⟩
    rcases show w = c ∨ w = !c by cases w <;> cases c <;> simp with rfl|rfl
    · rw [gu]; exact q.2.1.1
    rw [gv]; exact mem.1
  obtain ⟨h₁,h₂,q⟩ := apexCompasses_aux_pullPath R path Set.sdiff_subset
  have sub : R.v ⁻¹' B ⊆ W.rimᶜ := fun _ h h' ↦ h.2 (rim h')
  refine .inr ⟨a,⟨ha,sub h₁⟩,sub h₁,sub h₂,?_⟩
  exact Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨sub h.1,sub h.2.1,h.2.2⟩) _ _ q

theorem apexCompasses_aux_corners (h : ℕ) (hh : 3 ≤ h) (i : Fin 4) :
    corners h i ∈ sites h := by
  fin_cases i <;> simp [corners,sites] <;> (try split_ifs) <;> omega

theorem numberedCompass [Fintype V] [Fintype E] (K : PlaneWall.Wall G)
    (full : K.omitted = ∅) {h : ℕ} (ord : K.h = h + 1) (even : 2 ≤ h ∧ Even h)
    (steps : K.edges ⊆ S) (flat : K.Flat S) :
    ∃ (u m : ℕ) (Γ : Disk.Graph (Fin u) (Fin m))
      (R : apexCompasses_aux_copy G (K.compass S) (induced G S (K.compass S)) Γ)
      (W : Disk.Wall Γ (h+1)) (c : Fin 4 → Fin u) (Z : Disk.Flaps (Fin u) (Fin m)),
      Disk.isCompass W ∧ W.corners c ∧ Disk.rural Γ c Z ∧ W.rim = R.v ⁻¹' K.perimeter ∧
        R.v ∘ c = K.vertex ∘ corners K.h := by
  let D := K.compass S
  let T := induced G S D
  obtain ⟨u,m,Γ,⟨R⟩⟩ := apexCompasses_aux_number G D T (fun _ h ↦ h.2)
  have vs : K.vertices ⊆ D := by
    intro x hx
    by_cases r : x ∈ K.perimeter
    · exact .inl r
    exact .inr ⟨x,⟨hx,r⟩,r,r,.refl⟩
  have es : K.edges ⊆ T := fun e he ↦
    ⟨steps he,fun _ hv ↦ vs (.inr (Set.mem_iUnion₂.mpr ⟨_,he,hv⟩))⟩
  have hh : 3 ≤ K.h := by omega
  obtain ⟨W,noOmissions,vertex,incl,rim⟩ := apexCompasses_aux_convert R K full hh vs es
  let C := K.vertex ∘ corners K.h
  have matchCorners (c) (hc : W.corners c) : R.v ∘ c = C := by
    funext i
    obtain ⟨p,hp,eq⟩ := hc i
    rw [Function.comp_apply,hp,vertex]
    exact congrArg K.vertex (by simpa only [corners,Nat.even_iff] using eq)
  have package : ∃ W : Disk.Wall Γ K.h, W.omitted = ∅ ∧ W.compass Set.univ = Set.univ ∧
      W.flat Set.univ ∧ W.rim = R.v ⁻¹' K.perimeter ∧ ∃ c, W.corners c ∧ R.v ∘ c = C := by
    refine ⟨W,noOmissions,apexCompasses_aux_all K R W incl rim.subset,?_,rim,?_⟩
    · rintro ⟨c,P,Q,hc,hp,hq,dis,_,_⟩
      have path (M : Disk.Path Γ) (i j : Fin 4) (ends : M.between (c i) (c j)) :
          Joined G S (R.v '' Set.range M.v) (C i) (C j) := by
        rw [← matchCorners _ hc]
        exact apexCompasses_aux_path R M ends (fun k ↦ (R.edges.subset ⟨_,rfl⟩).1)
          fun k ↦ ⟨_,⟨k,rfl⟩,rfl⟩
      apply flat
      exact ⟨_,(Set.image_subset_range _ _).trans R.vertices.subset,
        _,(Set.image_subset_range _ _).trans R.vertices.subset,
        Set.disjoint_image_of_injective R.vinj dis,path P 0 2 hp,path Q 1 3 hq⟩
    let p (i) := apexCompasses_aux_point _ (apexCompasses_aux_corners _ hh i)
    have hc : W.corners (W.vertex ∘ p) := by
      intro i
      exact ⟨p i,rfl,by simp only [p,apexCompasses_aux_point,corners,Nat.even_iff]⟩
    exact ⟨_,hc,matchCorners _ hc⟩
  rw [ord] at package
  obtain ⟨W',om,allV,fl,rim',c,hc,eq⟩ := package
  obtain ⟨q,code,a,d,e,run⟩ := Disk.ruralDivisions
  obtain ⟨_,_,_,_,_,_,_,_,Z,rural,_⟩ := run W' c ⟨⟨even.1,even.2,om⟩,allV⟩ hc fl
  exact ⟨u,m,Γ,R,W',c,Z,⟨⟨even.1,even.2,om⟩,allV⟩,hc,rural,rim',eq⟩

end
end GroupOptimization.DeltaModularIP
end

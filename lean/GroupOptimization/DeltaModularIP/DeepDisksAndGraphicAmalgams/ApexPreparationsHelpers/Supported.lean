import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.ApexPreparationsHelpers.Partial
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexDeviceCompression

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces deviceSet)
open Shared.Binary (branchAtMost_width branchWidth_le_of_layout)

variable {p b α : ℕ}

private theorem findingRuralCompassWithApex_aux_widthMinor [Fintype E] [Fintype F] {V : BinarySpace E} {W : BinarySpace F}
    (h : Shared.HasMinor V W) : branchWidth W ≤ branchWidth V := by
  obtain ⟨I,U,m,g,rfl⟩ := h
  let _ := Fintype.ofEquiv F g
  rw [branchWidth_eq,branchWidth_eq,Shared.Binary.branchWidth_equiv]
  exact Shared.Binary.branchWidth_minor_le m

private theorem findingRuralCompassWithApex_aux_widthNear [Fintype E] (V W : BinarySpace E) (c : ℕ) (h : dist V W ≤ c) :
    branchWidth V ≤ branchWidth W + 2*c := by
  rw [branchWidth_eq,branchWidth_eq]
  apply branchWidth_le_of_layout
  have lift (w : ℕ) (X : Set E) (tree : Shared.Binary.Layout W w X) : Shared.Binary.Layout V (w+2*c) X := by
    have cost (Y : Set E) (hy : Shared.Binary.cutOrder W Y ≤ w) :
        Shared.Binary.cutOrder V Y ≤ w + 2*c := by
      rw [← conn_eq] at hy ⊢
      have bound := (abs_le.mp ((connectivityOfMinors V Y).2 W c h)).2
      omega
    induction tree with
    | leaf size low => exact .leaf size (cost _ low)
    | fork dis _ _ low ih it => exact .fork dis ih it (cost _ low)
  exact lift _ univ (branchAtMost_width W)

-- Pin the exterior in the dual case. The erased piece is contained
-- in the central labels, so these pins survive the erasure.
private theorem findingRuralCompassWithApex_aux_delete [Fintype E] (V : BinarySpace E) {X : Set E} (Y : Set X)
    (U : BinarySpace X) (hu : U = proj V X ∨ U = sect V X) :
    branchWidth (proj U Yᶜ) ≤ branchWidth (proj V (Subtype.val '' Y)ᶜ) := by
  let Z := (Subtype.val '' Y)ᶜ
  let f : ↥(Yᶜ) → Z := fun i ↦ ⟨i.val.val,fun h ↦ i.property
    (Subtype.val_injective.mem_set_image.mp h)⟩
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Z → E) h))
  refine findingRuralCompassWithApex_aux_widthMinor (V := proj V Z) (W := proj U Yᶜ) ?_
  rcases hu with rfl|rfl
  · have eq : proj (proj V X) Yᶜ = Shared.Replication.copies (proj V Z) f := by
      unfold proj Shared.Replication.copies
      rw [← Submodule.map_comp,← Submodule.map_comp]
      rfl
    rw [eq]
    exact Shared.Minor.refl.has.read_inj inj
  let pins := {i : Z | i.val ∉ X}
  apply (Shared.Grid.readMinor _ _).mpr
  refine ⟨pins,f,inj,fun i h ↦ h i.val.property,?_⟩
  ext y
  rw [Shared.Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩
    have off (u : ↥(Xᶜ)) : u.val ∈ Z := by
      rintro ⟨v,_,eq⟩
      exact u.property (eq ▸ v.property)
    exact ⟨_,⟨x,⟨hx,LinearMap.mem_ker.mpr (funext fun u ↦ zero ⟨u.val,off u⟩ u.property)⟩,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,⟨hx,zero⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,fun i hi ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨i.val,hi⟩,rfl⟩

theorem findingRuralCompassWithApex_aux_complements (p b α c w : ℕ) :
    ∀ᶠ h in atTop, ∀ (A : Central p b α), A.Hc.h = h →
      ∀ (P : Pieces A) (V : BinarySpace A.E) (pol : Bool),
        P.U = (if pol then dual A.checkV else A.checkV) →
        dist (if pol then dual A.Att else A.Att) V ≤ c → ∀ i,
          w ≤ branchWidth (proj V (Subtype.val '' deviceSet P.D i)ᶜ) := by
  let k := w + 2*c + 10
  filter_upwards [eventually_ge_atTop (2*(13*k)+1)] with h hh
  intro A eq P V pol hu he i
  let W := if pol then dual A.Att else A.Att
  have form : P.U = proj W A.R ∨ P.U = sect W A.R := by
    rw [hu]
    cases pol
    · exact .inl rfl
    exact .inr (dualProjectionRank A.Att A.R).1
  have large : 3*(13*k)^2 < (A.Hc.h-1)^2 := by
    have pos : 0 < (13*k)^2 := by unfold k; positivity
    have lb := Nat.pow_le_pow_left (show 2*(13*k) ≤ A.Hc.h-1 by
      rw [eq]
      exact Nat.le_sub_one_of_lt hh) 2
    rw [Nat.mul_pow] at lb
    omega
  let Y := deviceSet P.D i
  have high := findingRuralCompassWithApex_aux_wide A P k (by omega) (by omega) large i
  have sub := findingRuralCompassWithApex_aux_delete W Y P.U form
  have near := findingRuralCompassWithApex_aux_widthNear (proj W (Subtype.val '' Y)ᶜ) (proj V (Subtype.val '' Y)ᶜ) c
    ((Shared.Binary.distance_project_le W V _).trans he)
  change w ≤ branchWidth (proj V (Subtype.val '' Y)ᶜ)
  change k < branchWidth (proj P.U Yᶜ) + 2 at high
  omega

end

section

open scoped PlaneWall
open PlaneWall (Central Pieces Supports FlatWalls deviceSet)

variable {p b α p' : ℕ} {A : Central p b α} {P : Pieces A} {S : Supports P p'}

/-- The final devices come from the central compression. Retaining any subset
of them suffices for the width estimate. -/
def findingRuralCompassWithApex_aux_output (F : FlatWalls S) (pol : Bool) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (V' : BinarySpace A.E)
    (D : Compression A.E Y) (W V'' : BinarySpace Y),
    dist (if pol then dual A.Att else A.Att) V' ≤ 1 ∧ D.Realizes V' W ∧
    dist W V'' < p'.choose 2 ∧ RuralCompass V'' F.h ∧
    ∀ j, ∃ i, deviceSet D j = Subtype.val '' deviceSet P.D i

def findingRuralCompassWithApex_aux_result {X : Type} [Fintype X] (V : BinarySpace X)
    (pol : Bool) (b ν w h : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (V' : BinarySpace X)
    (D : Compression X Y) (W V'' : BinarySpace Y),
    dist (if pol then dual V else V) V' ≤ b + 1 ∧ D.Realizes V' W ∧
    dist W V'' < ν ∧ RuralCompass V'' h ∧
    ∀ j, w ≤ branchWidth (proj V' {e | D.tag e ≠ some j})

theorem findingRuralCompassWithApex_aux_return (F : FlatWalls S) (pol : Bool)
    (out : findingRuralCompassWithApex_aux_output F pol) (w : ℕ)
    (wide : ∀ V : BinarySpace A.E, dist (if pol then dual A.Att else A.Att) V ≤ 1 →
      ∀ i, w ≤ branchWidth (proj V (Subtype.val '' deviceSet P.D i)ᶜ))
    {X : Type} [finX : Fintype X] (V : BinarySpace X) (eq : A.E = X) (hv : HEq A.V V) :
    findingRuralCompassWithApex_aux_result V pol b (p'.choose 2) w F.h := by
  subst X
  have inst : finX = A.edgesFinite := Subsingleton.elim _ _
  subst finX
  obtain rfl := eq_of_heq hv
  obtain ⟨Y,f,V',D,W,V'',near,real,cost,rural,labels⟩ := out
  have close : dist (if pol then dual A.V else A.V) (if pol then dual A.Att else A.Att) ≤ b := by
    cases pol
    · exact A.close
    change dist (dual A.V) (dual A.Att) ≤ b
    rw [dist_eq,dual_eq,dual_eq,Shared.Binary.distance_dual]
    exact A.close
  refine ⟨Y,f,V',D,W,V'',?_,real,cost,rural,?_⟩
  · exact (Shared.Binary.distance_triangle _ _ _).trans (Nat.add_le_add close near)
  intro j
  obtain ⟨i,hi⟩ := labels j
  have bound := wide V' near i
  rw [← hi] at bound
  exact bound

end

section

open Set
open PlaneWall (sites links coord Subwall box center)

variable {Γ : PlaneWall.Graph U E} {H K' : PlaneWall.Wall Γ} {d : PlaneWall.Point}

theorem findingRuralCompassWithApex_aux_pull (sub : Subwall K' H d) {u : PlaneWall.Point}
    (inside : 2 < u.1 ∧ u.1+1 < 2*K'.h ∧ 1 < u.2 ∧ u.2 < K'.h)
    {l : PlaneWall.Point × PlaneWall.Point} (hl : l ∈ links H.h) (side : d+u = l.1 ∨ d+u = l.2) :
    ∃ m ∈ links K'.h, l = (d+m.1,d+m.2) := by
  let a := l.1-d
  let b := l.2-d
  have near (w : PlaneWall.Point) (endpt : w = l.1 ∨ w = l.2) :
      d + (w-d) = w ∧ w-d ∈ sites K'.h := by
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

theorem findingRuralCompassWithApex_aux_owner {v} (hv : v ∈ H.vertices) : ∃ u, v ∈ H.owns u := by
  rcases hv with ⟨u,hu,rfl⟩|hv
  · exact ⟨u,hu,.inl rfl⟩
  obtain ⟨e,he,hv⟩ := mem_iUnion₂.mp hv
  obtain ⟨l,hl,hp⟩ := mem_iUnion₂.mp he
  obtain ⟨i,hi,rfl⟩ := brickIncidences_aux_step H hp hv
  rcases hi.eq_or_lt with rfl|lt
  · exact ⟨_,hl.2.1,.inl (H.finish _ hp.1)⟩
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · exact ⟨_,hl.1,.inl (H.start _ hp.1)⟩
  exact ⟨_,hl.1,.inr ⟨l,hp.1,rfl,i,pos,lt,rfl⟩⟩

end

section

open Set
open PlaneWall (sites links coord Subwall box center parts Central)

variable {Γ : PlaneWall.Graph U E} {H K' : PlaneWall.Wall Γ} {d : PlaneWall.Point}
  {X : Type} [Fintype X] {V : BinarySpace X} {p b α : ℕ}

theorem findingRuralCompassWithApex_aux_up (sub : Subwall K' H d)
    (shift : ∀ u ∈ sites K'.h, d+u ∈ sites H.h) {x v} (h : v ∈ K'.owns x) :
    v ∈ H.owns (d+x) := by
  refine ⟨shift _ h.1,?_⟩
  rcases h.2 with eq|⟨l,hl,rfl,i,hi,lt,rfl⟩
  · exact .inl (eq.trans (sub.2.2.2.2.2.1 _ h.1))
  obtain ⟨off,len,nodes,_⟩ := sub.2.2.2.2.2.2 l hl.1
  refine .inr ⟨(d+l.1,d+l.2),⟨⟨shift _ hl.1.1,shift _ hl.1.2.1,?_⟩,off⟩,rfl,
    i,hi,by rw [← len]; exact lt,(nodes _ lt.le).symm⟩
  rcases hl.1.2.2 with he|⟨he,ho⟩
  · left
    simp [he,Prod.ext_iff,Nat.add_assoc]
  right
  refine ⟨by simp [he,Prod.ext_iff,Nat.add_assoc],?_⟩
  have a := sub.2.1
  have b := sub.2.2.1
  simp only [Nat.even_iff] at a b
  rw [Nat.odd_iff] at ho ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem findingRuralCompassWithApex_aux_inside {u x : PlaneWall.Point} (large : 8*α+32 ≤ h)
    (hu : u ∈ box h (1/2)) (close : ‖coord (d+u) - coord x‖ ≤ (α : ℝ)) :
    ∃ w : PlaneWall.Point, x = d+w ∧ 2 < w.1 ∧ w.1+1 < 2*h ∧ 1 < w.2 ∧ w.2 < h := by
  have a : 8*(α : ℝ)+32 ≤ h := by exact_mod_cast large
  obtain ⟨_,hx,hy⟩ := hu
  simp only [Prod.norm_def,coord,PlaneWall.center,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Nat.cast_add,max_le_iff,Real.norm_eq_abs,abs_le] at hx hy close
  have i : (d.1 : ℝ)+2 < x.1 ∧ (x.1 : ℝ)+1 < d.1 + 2*(h:ℝ) := by
    constructor <;> linarith [close.1.1,close.1.2]
  have j : (d.2 : ℝ)+1 < x.2 ∧ (x.2 : ℝ) < d.2 + (h:ℝ) := by
    constructor <;> linarith [close.2.1,close.2.2]
  norm_cast at i j
  refine ⟨x-d,?_⟩
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  omega

end

section

open Set
open scoped PlaneWall
open PlaneWall (sites coord box links Central Rectangular)

variable {p b α : ℕ}

private theorem findingRuralCompassWithApex_aux_frame (h : ℕ) (large : 100 ≤ h) :
    ∃ W, Rectangular h W ∧
      (∀ x ∈ sites h, x ∉ box h (1/2) → x ∈ W) ∧
      ∀ l ∈ links h, ∀ x ∈ ({l.1,l.2} : Set PlaneWall.Point), x ∈ W →
        ∀ y ∈ ({l.1,l.2} : Set PlaneWall.Point), y ∉ box h (1/3) := by
  let S : PlaneWall.Rectangle h := ⟨(3*h/5,3*h/10),(7*h/5,7*h/10),
    by constructor <;> simp <;> omega,by constructor <;> simp <;> omega,
    by constructor <;> simp <;> omega⟩
  let R : PlaneWall.Rectangle h := ⟨(1,1),(2*h,h),by simp,by simp,by simp; omega⟩
  let W := (sites h ∩ Icc R.lo R.hi) \ Icc S.lo S.hi
  have high : (100:ℝ) ≤ h := by exact_mod_cast large
  refine ⟨W,⟨R,.inr ⟨S,?_,?_,rfl⟩⟩,?_,?_⟩
  · constructor <;> simp [R,S] <;> omega
  · constructor <;> simp [R,S] <;> omega
  · intro x hx out
    refine ⟨⟨hx,⟨hx.1,hx.2.2.1⟩,hx.2.1,hx.2.2.2.1⟩,?_⟩
    rintro ⟨⟨a,b⟩,c,d⟩
    simp only [S] at a b c d
    have i : 3*(h:ℝ) ≤ 5*x.1 + 5 ∧ 5*(x.1:ℝ) ≤ 7*h := by norm_cast; omega
    have j : 3*(h:ℝ) ≤ 10*x.2 + 10 ∧ 10*(x.2:ℝ) ≤ 7*h := by norm_cast; omega
    apply out
    refine ⟨hx,?_⟩
    simp only [PlaneWall.center,coord,abs_le]
    constructor <;> constructor <;> linarith
  rintro l hl x hx ⟨_,off⟩ y hy ⟨_,a,b⟩
  simp only [PlaneWall.center,coord,abs_le] at a b
  have i : 3*(h:ℝ)+5 ≤ 5*y.1 ∧ 5*(y.1:ℝ)+5 ≤ 7*h := by constructor <;> linarith
  have j : 3*(h:ℝ)+10 ≤ 10*y.2 ∧ 10*(y.2:ℝ)+10 ≤ 7*h := by constructor <;> linarith
  norm_cast at i j
  apply off
  have step := hl.2.2
  simp only [mem_insert_iff,mem_singleton_iff,Prod.ext_iff] at hx hy step
  exact ⟨⟨by dsimp [S]; omega,by dsimp [S]; omega⟩,by dsimp [S]; omega,by dsimp [S]; omega⟩

private theorem findingRuralCompassWithApex_aux_fringe (A : Central p b α) (high : 100 ≤ A.Hc.h) :
    ∃ v : A.Vtx, ∀ a : Bits A.Vtx, (∀ e ∈ A.fringe, PlaneWall.gradient A.G a e.val = 0) →
      ∀ u ∈ sites A.Hc.h, u ∉ box A.Hc.h (1/2) → ∀ w ∈ A.Hc.owns u, a w = a v := by
  obtain ⟨W,rect,cover,gap⟩ := findingRuralCompassWithApex_aux_frame _ high
  let B := {e ∈ A.Hc.edges | (A.Hc.location e ∩ W).Nonempty}
  obtain ⟨⟨⟨v,hv⟩,linked⟩,owned,_⟩ := bricksInRectangles A.Hc A.subwall.1 W rect
  refine ⟨v,?_⟩
  have fringe (e) (he : e ∈ B) : (⟨e,.inl he.1⟩ : A.R) ∈ A.fringe := by
    refine ⟨he.1,disjoint_left.mpr ?_⟩
    rintro y (loc|⟨_,Q,hQ,eq,_⟩) hy
    · obtain ⟨x,⟨l,hl,⟨ok,i,hi,ei⟩,hx⟩,hw⟩ := he.2
      obtain ⟨m,_,⟨ok',j,hj,ej⟩,hm⟩ := loc
      have same : (l,i) = (m,j) := A.Hc.privateEdges
        (show (l,i) ∈ _ from ⟨ok,hi⟩) (show (m,j) ∈ _ from ⟨ok',hj⟩) (ei.trans ej.symm)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact gap l hl x hx hw y hm hy
    exact hQ.1.1 eq ((findingRuralCompassWithApex_aux_inner (A := A)).1 he.1)
  intro a ha u hu off w hw
  have path := (linked v hv w (owned _ (cover _ hu off) hw)).2.2
  generalize w = z at path ⊢
  induction path with
  | refl => rfl
  | tail prev edge ih =>
    obtain ⟨_,_,e,he,t,rfl,rfl⟩ := edge
    have zero := ha _ (fringe e he)
    change a (A.G e true) - a (A.G e false) = 0 at zero
    exact Eq.trans (by cases t; exact sub_eq_zero.mp zero; exact (sub_eq_zero.mp zero).symm) ih

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central sites links box parts gradient)
open Shared.Clique.Pasting (dot_eq dot_cut)

variable {p b α : ℕ} (A : Central p b α)

private theorem findingRuralCompassWithApex_aux_origSite {u} (hu : u ∈ sites A.Hc.h) : A.d + u ∈ sites A.H.h := by
  have h := (A.margin u ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩).1
  obtain ⟨_,_,_,_,_,eq⟩ := A.square
  rw [eq] at h
  exact h.1

private theorem findingRuralCompassWithApex_aux_externalEdge (high : 100 ≤ A.Hc.h)
    {u} (hu : u ∈ box A.Hc.h (1/2)) {v} (hv : v ∈ A.Hc.owns u)
    {e} (he : e ∈ A.H.edges) (ev : v ∈ range (A.G e)) : e ∈ A.Hc.edges := by
  obtain ⟨l,hl,hp⟩ := mem_iUnion₂.mp he
  obtain ⟨i,hi,ie⟩ := brickIncidences_aux_step A.H hp ev
  have finish {m} (hm : m ∈ links A.Hc.h) (eq : l = (A.d+m.1,A.d+m.2)) : e ∈ A.Hc.edges := by
    obtain ⟨_,len,_,edge⟩ := A.subwall.2.2.2.2.2.2 _ hm
    subst l
    obtain ⟨_,j,hj,rfl⟩ := hp
    rw [← len] at hj
    exact mem_iUnion₂.mpr ⟨m,hm,⟨hm,by simp [A.subwall.1]⟩,j,hj,edge _ hj⟩
  have own := findingRuralCompassWithApex_aux_up A.subwall (fun _ h ↦ findingRuralCompassWithApex_aux_origSite A h) hv
  rcases own.2 with eq|⟨m,hm,hmu,j,pos,lt,node⟩
  · have deep : 2 < u.1 ∧ u.1+1 < 2*A.Hc.h ∧ 1 < u.2 ∧ u.2 < A.Hc.h := by
      obtain ⟨w,h,inside⟩ := findingRuralCompassWithApex_aux_inside (d := A.d) (x := A.d+u) (α := 0)
        (by omega) hu (by simp)
      exact (add_left_cancel h).symm ▸ inside
    have ends : A.d+u = l.1 ∨ A.d+u = l.2 := by
      rcases Nat.eq_zero_or_pos i with rfl|pos
      · exact .inl (A.H.distinct own.1 hl.1 (eq.symm.trans (ie.symm.trans (A.H.start l hp.1))))
      rcases hi.eq_or_lt with rfl|lt
      · exact .inr (A.H.distinct own.1 hl.2.1 (eq.symm.trans (ie.symm.trans (A.H.finish l hp.1))))
      exact False.elim (A.H.fresh _ hp.1 _ pos lt ⟨_,own.1,(ie.trans eq).symm⟩)
    obtain ⟨m,hm,heq⟩ := findingRuralCompassWithApex_aux_pull A.subwall deep hl ends
    exact finish hm heq
  obtain ⟨k,hk,_,t,pt,lt',kt⟩ := hv.2.resolve_left (by
    intro bad
    exact A.H.fresh _ hm _ pos lt ⟨_,own.1,
      ((A.subwall.2.2.2.2.2.1 _ hu.1).symm.trans bad.symm).trans node.symm⟩)
  obtain ⟨off,len,nodes,_⟩ := A.subwall.2.2.2.2.2.2 k hk.1
  let g := (A.d+k.1,A.d+k.2)
  have ok : g ∈ links A.H.h \ A.H.omitted := by
    refine ⟨⟨findingRuralCompassWithApex_aux_origSite A hk.1.1,findingRuralCompassWithApex_aux_origSite A hk.1.2.1,?_⟩,off⟩
    rcases hk.1.2.2 with h|⟨h,ho⟩
    · left
      simp [g,h,Prod.ext_iff,Nat.add_assoc]
    right
    refine ⟨by simp [g,h,Prod.ext_iff,Nat.add_assoc],?_⟩
    obtain ⟨a,ha⟩ := A.subwall.2.1
    obtain ⟨b,hb⟩ := A.subwall.2.2.1
    rw [Nat.odd_iff] at ho ⊢
    simp only [g,Prod.fst_add,Prod.snd_add]
    omega
  have notOrig : v ∉ A.H.vertex '' sites A.H.h := by
    intro h
    exact A.H.fresh _ hm _ pos lt (node.symm ▸ h)
  have mid : 0 < i ∧ i < A.H.length l := by
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · exact False.elim (notOrig ⟨_,hl.1,(A.H.start l hp.1).symm.trans ie⟩)
    rcases hi.eq_or_lt with rfl|lt
    · exact False.elim (notOrig ⟨_,hl.2.1,(A.H.finish l hp.1).symm.trans ie⟩)
    exact ⟨pos,lt⟩
  have same : (l,i) = (g,t) := by
    apply A.H.privateVertices
    · exact ⟨hp.1,mid⟩
    · exact ⟨ok,pt,len ▸ lt'⟩
    exact ie.trans (kt.symm.trans (nodes _ lt'.le))
  exact finish hk.1 (congrArg Prod.fst same)

private theorem findingRuralCompassWithApex_aux_externalPart {a : Bits A.Vtx} {y : Bits A.E}
    (read : ∀ z ∈ A.T, y ⬝ᵥ z = a ⬝ᵥ A.P z)
    (zero : ∀ u ∈ sites A.Hc.h, u ∉ box A.Hc.h (1/2) → ∀ w ∈ A.Hc.owns u, a w = 0)
    (ground : a (A.H.vertex A.o) = 0) (z) (hz : z ∈ A.T) :
    A.R.indicator y ⬝ᵥ z = A.Hc.vertices.indicator a ⬝ᵥ A.P z := by
  have gen := Shared.Relations.span_elementary A.T hz
  clear hz
  induction gen using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,dotProduct_add,dotProduct_add,hx,hy]
  | smul c x _ hx => rw [map_smul,dotProduct_smul,dotProduct_smul,hx]
  | mem z hz =>
    obtain ⟨Q,hQ,sub⟩ := elementaryInComponent A.T z hz
    have hpart : Q ∈ parts A.H A.T := by
      refine ⟨?_,hQ⟩
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.2.1
      have eq := hQ.2.2 (Q ∩ A.H.edgesᶜ) inter_subset_left
        ⟨i,sub hi,A.offWall _ hz.1 hi⟩ (fun x hx ↦ by
          rw [← indicator_indicator,indicator_eq_self.2 (A.offWall _ hx)]
          exact hQ.2.1 x hx)
      exact fun e h ↦ (show e ∈ Q ∩ A.H.edgesᶜ from eq.symm ▸ h).2
    have reads {v} (hv : A.P z v ≠ 0) : v ∈ PlaneWall.readsPart A.T A.P Q :=
      ⟨z,hz.1,sub,hv⟩
    rw [dotProduct_comm, dotProduct_comm (A.Hc.vertices.indicator a)]
    by_cases keep : Q ∈ A.retained
    · obtain ⟨u,hu,active⟩ := keep.2
      have left : Q ⊆ A.R := fun _ h ↦ .inr ⟨Q,keep,h⟩
      rw [dot_eq sub (show EqOn (A.R.indicator y) y Q from
        fun _ he ↦ indicator_of_mem (left he) _),dotProduct_comm,read _ hz.1,dotProduct_comm a]
      symm
      apply dot_eq (Subset.rfl : support (A.P z) ⊆ _)
      intro v hv
      by_cases e : v = A.H.vertex A.o
      · subst v
        simp [A.groundOutside,ground]
      exact indicator_of_mem (A.retainedReads _ hpart _ hu active ⟨reads hv,e⟩) _
    have off (e) (he : e ∈ Q) : e ∉ A.R := by
      rintro (h|⟨B,hB,he'⟩)
      · exact hpart.1 he ((findingRuralCompassWithApex_aux_inner (A := A)).1 h)
      exact keep ((findingRuralCompassWithApex_aux_compEq hQ hB.1.2 he he').symm ▸ hB)
    rw [dot_eq sub (show EqOn (A.R.indicator y) 0 Q from
      fun _ he ↦ indicator_of_notMem (off _ he) _),dotProduct_zero]
    symm
    suffices EqOn (A.Hc.vertices.indicator a) 0 (support (A.P z)) by
      rw [dot_eq (Subset.rfl : support (A.P z) ⊆ _) this,dotProduct_zero]
    intro v hv
    by_cases mem : v ∈ A.Hc.vertices
    · rw [indicator_of_mem mem]
      obtain ⟨u,hu⟩ := findingRuralCompassWithApex_aux_owner mem
      refine zero u hu.1 (fun h ↦ keep ⟨hpart,u,h,?_⟩) v hu
      have own := findingRuralCompassWithApex_aux_up A.subwall (fun _ h ↦ findingRuralCompassWithApex_aux_origSite A h) hu
      exact ⟨own.1,v,own,reads hv,by simp⟩
    exact indicator_of_notMem mem _

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central sites box gradient)

variable {p b α : ℕ} (A : Central p b α)

private theorem findingRuralCompassWithApex_aux_ground {y} (hy : y ∈ A.Att) :
    ∃ a, EqOn y (gradient A.G a) A.H.edges ∧
      (∀ z ∈ A.T, y ⬝ᵥ z = a ⬝ᵥ A.P z) ∧ a (A.H.vertex A.o) = 0 := by
  obtain ⟨a,grad,read⟩ := (A.readings y).mp hy
  let c := a (A.H.vertex A.o)
  refine ⟨a - fun _ ↦ c,?_,?_,sub_self _⟩
  · intro e he
    rw [grad he]
    change a _ - a _ = (a _ - c) - (a _ - c)
    abel
  intro z hz
  rw [read z hz,sub_dotProduct]
  have zero : (fun _ ↦ c) ⬝ᵥ A.P z = 0 := by
    rw [dotProduct,← Finset.mul_sum,A.even _ hz,mul_zero]
  rw [zero,sub_zero]

private theorem findingRuralCompassWithApex_aux_isolate (high : 100 ≤ A.Hc.h) :
    ∃ v : A.Vtx, ∀ (y : Bits A.E) (a : Bits A.Vtx),
      EqOn y (gradient A.G a) A.H.edges → (∀ z ∈ A.T, y ⬝ᵥ z = a ⬝ᵥ A.P z) →
      a (A.H.vertex A.o) = 0 → (∀ e ∈ A.fringe, y e.val = 0) →
      a v = 0 → A.R.indicator y ∈ A.Att := by
  obtain ⟨v,hv⟩ := findingRuralCompassWithApex_aux_fringe A high
  refine ⟨v,?_⟩
  intro y a grad read ground zero base
  have fringe (u) (hu : u ∈ sites A.Hc.h) (off : u ∉ box A.Hc.h (1/2)) (w)
      (hw : w ∈ A.Hc.owns u) : a w = 0 :=
    (hv a (fun e he ↦ (grad ((findingRuralCompassWithApex_aux_inner (A := A)).1 he.1)).symm.trans (zero e he))
      u hu off w hw).trans base
  apply (A.readings _).mpr
  refine ⟨A.Hc.vertices.indicator a,?_,findingRuralCompassWithApex_aux_externalPart A read fringe ground⟩
  intro e he
  by_cases mem : e ∈ A.Hc.edges
  · rw [indicator_of_mem (show e ∈ A.R from .inl mem),grad he]
    have endpt (i) : A.G e i ∈ A.Hc.vertices :=
      .inr (mem_iUnion₂.mpr ⟨e,mem,mem_range_self i⟩)
    change a _ - a _ = A.Hc.vertices.indicator a _ - A.Hc.vertices.indicator a _
    rw [indicator_of_mem (endpt true),indicator_of_mem (endpt false)]
  have out : e ∉ A.R := by
    rintro (h|⟨Q,hQ,h⟩)
    · exact mem h
    exact hQ.1.1 h he
  have vanish (i) : A.Hc.vertices.indicator a (A.G e i) = 0 := by
    by_cases hit : A.G e i ∈ A.Hc.vertices
    · rw [indicator_of_mem hit]
      obtain ⟨u,hu⟩ := findingRuralCompassWithApex_aux_owner hit
      exact fringe u hu.1 (fun h ↦ mem (findingRuralCompassWithApex_aux_externalEdge A high h hu he (mem_range_self i))) _ hu
    exact indicator_of_notMem hit _
  rw [indicator_of_notMem out]
  change 0 = A.Hc.vertices.indicator a _ - A.Hc.vertices.indicator a _
  rw [vanish,vanish,sub_self]

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces gradient)
open Shared.Binary (restrictCoords mem_sectionSpace sectionSpace_le_project)

variable {p b α : ℕ} (A : Central p b α)

/-- Extend the central words that vanish on the fringe by zero. Their
classes modulo the attached space span at most one dimension. -/
private theorem findingRuralCompassWithApex_aux_edit (high : 100 ≤ A.Hc.h) :
    ∃ V : BinarySpace A.E, dist A.Att V ≤ 1 ∧ proj V A.R = A.checkV ∧
      ∀ x ∈ A.checkV, (∀ e ∈ A.fringe, x e = 0) → x ∈ sect V A.R := by
  let Y := {y ∈ A.Att | ∀ e ∈ A.fringe, y e.val = 0}
  let Z := A.R.indicator '' Y
  let V := A.Att ⊔ Submodule.span (ZMod 2) Z
  refine ⟨V,?_,?_,?_⟩
  · obtain ⟨v,isolate⟩ := findingRuralCompassWithApex_aux_isolate A high
    have pair {x y} (hx : x ∈ Z) (hy : y ∈ Z) (nx : x ∉ A.Att) (ny : y ∉ A.Att) :
        x - y ∈ A.Att := by
      obtain ⟨x,⟨hx,fx⟩,rfl⟩ := hx
      obtain ⟨y,⟨hy,fy⟩,rfl⟩ := hy
      obtain ⟨a,ga,ra,ha⟩ := findingRuralCompassWithApex_aux_ground A hx
      obtain ⟨b,gb,rb,hb⟩ := findingRuralCompassWithApex_aux_ground A hy
      have na : a v ≠ 0 := fun h ↦ nx (isolate x a ga ra ha fx h)
      have nb : b v ≠ 0 := fun h ↦ ny (isolate y b gb rb hb fy h)
      have same : ∀ s t : ZMod 2, s ≠ 0 → t ≠ 0 → s = t := by decide
      have eq : A.R.indicator x - A.R.indicator y = A.R.indicator (x-y) := by
        funext e
        by_cases h : e ∈ A.R <;> simp [h]
      rw [eq]
      apply isolate (x-y) (a-b)
      · intro e he
        rw [map_sub,Pi.sub_apply,Pi.sub_apply,ga he,gb he]
      · intro z hz
        rw [sub_dotProduct,sub_dotProduct,ra _ hz,rb _ hz]
      · rw [Pi.sub_apply,ha,hb,sub_self]
      · intro e he
        rw [Pi.sub_apply,fx _ he,fy _ he,sub_self]
      exact sub_eq_zero.mpr (same _ _ na nb)
    rw [dist_eq,Shared.Binary.distance_of_le (show A.Att ≤ V from le_sup_left)]
    by_cases sub : Z ⊆ A.Att
    · have h : V = A.Att := sup_eq_left.mpr (Submodule.span_le.mpr sub)
      rw [h,Nat.sub_self]
      exact Nat.zero_le _
    obtain ⟨x,hx,nx⟩ := not_subset.mp sub
    let L := Submodule.span (ZMod 2) {x}
    have le : V ≤ A.Att ⊔ L := by
      refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      intro y hy
      by_cases mem : y ∈ A.Att
      · exact (le_sup_left : A.Att ≤ A.Att ⊔ L) mem
      exact Submodule.mem_sup.mpr ⟨y-x,pair hy hx mem nx,x,Submodule.subset_span rfl,
        sub_add_cancel _ _⟩
    have rank : finrank (ZMod 2) L ≤ 1 :=
      (finrank_span_le_ncard _ (finite_singleton x)).trans_eq (ncard_singleton x)
    have bound := Submodule.finrank_mono le
    have eq := Submodule.finrank_sup_add_finrank_inf_eq A.Att L
    omega
  · have le : V ≤ findingRuralCompassWithApex_aux_restore A.checkV := by
      refine sup_le (fun y hy ↦ ⟨y,hy,rfl⟩) (Submodule.span_le.mpr ?_)
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y,hy.1,funext fun e ↦ (indicator_of_mem e.property y).symm⟩
    exact le_antisymm (fun _ ⟨_,hy,eq⟩ ↦ eq ▸ le hy)
      (Submodule.map_mono (show A.Att ≤ V from le_sup_left))
  rintro _ ⟨x,hx,rfl⟩ zero
  apply mem_sectionSpace.mpr
  refine ⟨A.R.indicator x,(le_sup_right : Submodule.span (ZMod 2) Z ≤ V)
    (Submodule.subset_span ⟨x,⟨hx,zero⟩,rfl⟩),?_,?_⟩
  · exact funext fun i ↦ indicator_of_notMem i.property _
  exact funext fun i ↦ indicator_of_mem i.property _

structure findingRuralCompassWithApex_aux_local (U : BinarySpace A.R) (V : BinarySpace A.E) : Prop where
  lift : U ≤ proj V A.R
  agree : ∀ x ∈ V, ∃ u ∈ U, ∀ i ∉ A.fringe, x i.val = u i
  pin : ∀ u ∈ U, (∀ i ∈ A.fringe, u i = 0) → u ∈ sect V A.R

private theorem findingRuralCompassWithApex_aux_polar (P : Pieces A) (pol : Bool)
    (hu : P.U = if pol then dual A.checkV else A.checkV) :
    ∃ V : BinarySpace A.E, dist (if pol then dual A.Att else A.Att) V ≤ 1 ∧
      findingRuralCompassWithApex_aux_local A P.U V := by
  have high := P.large.1
  obtain ⟨V,near,eq,pin⟩ := findingRuralCompassWithApex_aux_edit A (by omega)
  rw [hu]
  cases pol
  · exact ⟨V,near,eq.ge,fun x hx ↦ ⟨_,eq ▸ (show read (ZMod 2) Subtype.val x ∈ proj V A.R
        from ⟨x,hx,rfl⟩),fun _ _ ↦ rfl⟩,pin⟩
  change ∃ T, dist (dual A.Att) T ≤ 1 ∧ findingRuralCompassWithApex_aux_local A (dual A.checkV) T
  rw [← eq]
  refine ⟨dual V,?_,?_,?_,?_⟩
  · rw [dist_eq,dual_eq,dual_eq,Shared.Binary.distance_dual]
    exact near
  · rw [(dualProjectionRank V A.R).1]
    exact sectionSpace_le_project _ _
  · intro x hx
    let J := A.fringeᶜ
    have sub : sect A.checkV J ≤ sect (sect V A.R) J := by
      intro y hy
      obtain ⟨z,hz,off,h⟩ := mem_sectionSpace.mp hy
      refine mem_sectionSpace.mpr ⟨z,pin _ hz ?_,off,h⟩
      exact fun e he ↦ congrFun off ⟨e,fun ne ↦ ne he⟩
    have anti := Shared.Binary.dual_antitone sub
    rw [sect_eq,sect_eq,sect_eq,Shared.Binary.dual_sectionSpace,
      Shared.Binary.dual_sectionSpace,Shared.Binary.dual_sectionSpace] at anti
    have mem : restrictCoords (ZMod 2) A.R x ∈ proj (dual V) A.R := ⟨x,hx,rfl⟩
    obtain ⟨u,hu,h⟩ := anti (show restrictCoords (ZMod 2) J (restrictCoords (ZMod 2) A.R x) ∈
      proj (proj (dual V) A.R) J from ⟨_,mem,rfl⟩)
    rw [eq]
    exact ⟨u,hu,fun e he ↦ (congrFun h ⟨e,he⟩).symm⟩
  rw [(dualProjectionRank V A.R).1]
  exact fun _ h _ ↦ h

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces deviceSet)

variable {p b α : ℕ} {A : Central p b α} {P : Pieces A}

/-- Moving the physical coordinates of a device leaves every pin test unchanged. -/
private def findingRuralCompassWithApex_aux_move (D : Device E) (e : E ≃ I) : Device I where
  rel := D.rel.comap ((LinearMap.id : Bits (Fin 2) →ₗ[ZMod 2] Bits (Fin 2)).prodMap
    (read (ZMod 2) e))
  total z := by
    obtain ⟨x,hx⟩ := D.total z
    refine ⟨x ∘ e.symm,?_⟩
    change (z,fun i ↦ x (e.symm (e i))) ∈ D.rel
    simpa using hx

private theorem findingRuralCompassWithApex_aux_moveMarks (D : Device E) (e : E ≃ I) :
    (findingRuralCompassWithApex_aux_move D e).marks = D.marks := by
  ext j
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨S,h⟩
    refine ⟨e ⁻¹' S,fun z ↦ (h z).trans ?_⟩
    constructor
    · rintro ⟨x,hx,zero⟩
      exact ⟨x ∘ e,hx,fun i hi ↦ zero _ hi⟩
    rintro ⟨x,hx,zero⟩
    refine ⟨x ∘ e.symm,?_,fun i hi ↦ zero _ (show e (e.symm i) ∈ S by simpa)⟩
    change (z,fun i ↦ x (e.symm (e i))) ∈ D.rel
    simpa using hx
  rintro ⟨S,h⟩
  refine ⟨e.symm ⁻¹' S,fun z ↦ (h z).trans ?_⟩
  constructor
  · rintro ⟨x,hx,zero⟩
    refine ⟨x ∘ e.symm,?_,fun i hi ↦ zero _ hi⟩
    change (z,fun i ↦ x (e.symm (e i))) ∈ D.rel
    simpa using hx
  rintro ⟨x,hx,zero⟩
  exact ⟨x ∘ e,hx,fun i hi ↦ zero _ (show e.symm (e i) ∈ S by simpa)⟩

/-- Number the devices that do not meet the fringe. -/
structure findingRuralCompassWithApex_aux_list (P : Pieces A) where
  m : ℕ
  k : Fin m ↪ Fin P.D.count
  selected : ∀ j, j ∈ range k ↔ Disjoint (deviceSet P.D j) A.fringe
  tag : A.E → Option (Fin m)
  group : ∀ i, tag ⁻¹' {some i} = Subtype.val '' deviceSet P.D (k i)

private theorem findingRuralCompassWithApex_aux_listed (P : Pieces A) : Nonempty (findingRuralCompassWithApex_aux_list P) := by
  let I := {j | Disjoint (deviceSet P.D j) A.fringe}
  let q := (Fintype.equivFin I).symm
  let k := q.toEmbedding.trans (Embedding.subtype (· ∈ I))
  let B (i) := Subtype.val '' deviceSet P.D (k i)
  let tag (e) := if h : ∃ i, e ∈ B i then some h.choose else none
  refine ⟨⟨_,k,?_,tag,?_⟩⟩
  · intro j
    exact ⟨by rintro ⟨i,rfl⟩; exact (q i).property,
      fun h ↦ ⟨q.symm ⟨j,h⟩,congrArg Subtype.val (q.apply_symm_apply _)⟩⟩
  intro i
  ext e
  change tag e = some i ↔ e ∈ B i
  unfold tag
  split_ifs with h
  · rw [Option.some.injEq]
    refine ⟨fun eq ↦ eq ▸ h.choose_spec,fun he ↦ ?_⟩
    obtain ⟨x,hx,xe⟩ := h.choose_spec
    obtain ⟨y,hy,ye⟩ := he
    obtain rfl : x = y := Subtype.ext (xe.trans ye.symm)
    exact k.injective (Option.some.inj ((show P.D.tag x = some _ from hx).symm.trans hy))
  exact iff_of_false (by simp) (fun hi ↦ h ⟨i,hi⟩)

variable (L : findingRuralCompassWithApex_aux_list P)

private def findingRuralCompassWithApex_aux_block (i : Fin L.m) :
    deviceSet P.D (L.k i) ≃ ↥(L.tag ⁻¹' {some i}) := by
  let f : deviceSet P.D (L.k i) → ↥(L.tag ⁻¹' {some i}) :=
    fun e ↦ ⟨e.val.val,by rw [L.group]; exact ⟨e.val,e.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have eq := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext eq)
  rintro ⟨x,hx⟩
  rw [L.group] at hx
  obtain ⟨e,he,rfl⟩ := hx
  exact ⟨⟨e,he⟩,rfl⟩

private abbrev findingRuralCompassWithApex_aux_marks := Σ i : Fin L.m, ↥(P.D.device (L.k i)).marks

private abbrev findingRuralCompassWithApex_aux_labels :=
  {x // L.tag x = none} ⊕ findingRuralCompassWithApex_aux_marks L

private def findingRuralCompassWithApex_aux_compression : Compression A.E (findingRuralCompassWithApex_aux_labels L) where
  count := L.m
  tag := L.tag
  device i := findingRuralCompassWithApex_aux_move (P.D.device (L.k i)) (findingRuralCompassWithApex_aux_block L i)
  coord := Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun i ↦
    Set.equivOfEq (findingRuralCompassWithApex_aux_moveMarks (P.D.device (L.k i)) (findingRuralCompassWithApex_aux_block L i)))

private theorem findingRuralCompassWithApex_aux_inDevice (i : Fin L.m) (z : Bits (Fin 2)) (x : Bits A.E) :
    (z,fun e ↦ x e.val) ∈ ((findingRuralCompassWithApex_aux_compression L).device i).rel ↔
    (z,fun e ↦ x e.val.val) ∈ (P.D.device (L.k i)).rel := by
  let f := read (ZMod 2) (findingRuralCompassWithApex_aux_block L i)
  change (z,f (fun e ↦ x e.val)) ∈ (P.D.device (L.k i)).rel ↔ _
  rfl

private theorem findingRuralCompassWithApex_aux_matchMarks (i : Fin L.m) (z : Bits (Fin 2)) (y : Bits (findingRuralCompassWithApex_aux_labels L)) :
    (∀ j : ((findingRuralCompassWithApex_aux_compression L).device i).marks,
      y ((findingRuralCompassWithApex_aux_compression L).coord (.inr ⟨i,j⟩)) = j.val z) ↔
    (∀ j : (P.D.device (L.k i)).marks, y (.inr ⟨i,j⟩) = j.val z) := by
  let f := Set.equivOfEq (findingRuralCompassWithApex_aux_moveMarks (P.D.device (L.k i)) (findingRuralCompassWithApex_aux_block L i))
  exact ⟨fun h j ↦ h (f.symm j), fun h j ↦ h (f j)⟩

private theorem findingRuralCompassWithApex_aux_newTag (e : A.R) (i : Fin L.m) :
    L.tag e.val = some i ↔ P.D.tag e = some (L.k i) := by
  change e.val ∈ L.tag ⁻¹' {some i} ↔ _
  rw [L.group]
  exact ⟨by rintro ⟨y,hy,he⟩; exact (show y = e from Subtype.ext he) ▸ hy,fun h ↦ ⟨e,h,rfl⟩⟩

private theorem findingRuralCompassWithApex_aux_untouched (e : A.R) (h : P.D.tag e = none) : L.tag e.val = none := by
  cases eq : L.tag e.val with
  | none => rfl
  | some i => exact False.elim (by simpa [h] using (findingRuralCompassWithApex_aux_newTag L e i).mp eq)

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces deviceSet)

variable {p b α : ℕ} {A : Central p b α} {P : Pieces A}
  (L : findingRuralCompassWithApex_aux_list P) {V : BinarySpace A.E}

def findingRuralCompassWithApex_aux_word (P : Pieces A) (u : Bits A.R) (g : Bits P.J) :=
  (∀ e, g (P.D.coord (.inl e)) = u e.val) ∧
    ∀ i, ∃ z, (z, fun e ↦ u e.val) ∈ (P.D.device i).rel ∧
      ∀ j : (P.D.device i).marks, g (P.D.coord (.inr ⟨i,j⟩)) = j.val z

private def findingRuralCompassWithApex_aux_source (i : findingRuralCompassWithApex_aux_marks L) : P.J := P.D.coord (.inr ⟨L.k i.1,i.2⟩)

/-- Use the coordinates of the original word on the uncompressed pieces,
and the corresponding gradient coordinates for the selected devices. -/
private def findingRuralCompassWithApex_aux_record (x : Bits A.E) (g : Bits P.J) : Bits (findingRuralCompassWithApex_aux_labels L) :=
  Sum.elim (fun e ↦ x e.val) (fun i ↦ g (findingRuralCompassWithApex_aux_source L i))

def findingRuralCompassWithApex_aux_short (V : BinarySpace A.E) : BinarySpace (findingRuralCompassWithApex_aux_labels L) where
  carrier := {y | ∃ x ∈ V, ∃ g ∈ P.bar, ∃ u, findingRuralCompassWithApex_aux_word P u g ∧
    (∀ i ∉ A.fringe, x i.val = u i) ∧ findingRuralCompassWithApex_aux_record L x g = y}
  zero_mem' := by
    refine ⟨0,V.zero_mem,0,P.bar.zero_mem,0,⟨fun _ ↦ rfl,fun i ↦ ?_⟩,fun _ _ ↦ rfl,?_⟩
    · exact ⟨0,(P.D.device i).rel.zero_mem,fun j ↦ (map_zero j.val).symm⟩
    funext i
    cases i <;> rfl
  add_mem' := by
    rintro _ _ ⟨x,hx,g,hg,u,⟨f,t⟩,e,rfl⟩ ⟨x',hx',g',hg',u',⟨f',t'⟩,e',rfl⟩
    refine ⟨x+x',V.add_mem hx hx',g+g',P.bar.add_mem hg hg',u+u',
      ⟨fun j ↦ congrArg₂ (· + ·) (f j) (f' j),?_⟩,
      fun i hi ↦ congrArg₂ (· + ·) (e i hi) (e' i hi),?_⟩
    · intro i
      obtain ⟨z,hz,m⟩ := t i
      obtain ⟨w,hw,n⟩ := t' i
      exact ⟨z+w,(P.D.device i).rel.add_mem hz hw,fun j ↦
        (congrArg₂ (· + ·) (m j) (n j)).trans (map_add j.val z w).symm⟩
    funext i
    cases i <;> rfl
  smul_mem' := by
    rintro c _ ⟨x,hx,g,hg,u,⟨f,t⟩,e,rfl⟩
    refine ⟨c • x,V.smul_mem c hx,c • g,P.bar.smul_mem c hg,c • u,
      ⟨fun j ↦ congrArg (c • ·) (f j),?_⟩,fun i hi ↦ congrArg (c • ·) (e i hi),?_⟩
    · intro i
      obtain ⟨z,hz,m⟩ := t i
      exact ⟨c • z,(P.D.device i).rel.smul_mem c hz,fun j ↦
        (congrArg (c • ·) (m j)).trans (map_smul j.val c z).symm⟩
    funext i
    cases i <;> rfl

private theorem findingRuralCompassWithApex_aux_safe {e : A.R} {i} (he : P.D.tag e = some (L.k i)) : e ∉ A.fringe :=
  disjoint_left.mp ((L.selected _).mp (mem_range_self i)) he

private theorem findingRuralCompassWithApex_aux_fix (x x' : Bits A.E)
    (free : ∀ e, L.tag e = none → x e = x' e)
    (i : Fin P.D.count) (hi : i ∉ range L.k) (e : deviceSet P.D i) : x e.val.val = x' e.val.val := by
  apply free
  cases h : L.tag e.val.val with
  | none => rfl
  | some j => exact False.elim (hi ⟨j,Option.some.inj
      (((findingRuralCompassWithApex_aux_newTag L e.val j).mp h).symm.trans e.property)⟩)

private theorem findingRuralCompassWithApex_aux_realizes (hv : findingRuralCompassWithApex_aux_local A P.U V) :
    (findingRuralCompassWithApex_aux_compression L).Realizes V (findingRuralCompassWithApex_aux_short L V) := by
  have real := (apexDeviceCompression P).2
  constructor
  · rintro _ ⟨x,_,g,hg,_,_,_,rfl⟩ i
    obtain ⟨z,hz⟩ := real.1 g hg (L.k i)
    exact ⟨z,(findingRuralCompassWithApex_aux_matchMarks L i z _).mpr hz⟩
  intro x
  constructor
  · intro hx
    obtain ⟨u,hu,agree⟩ := hv.agree x hx
    obtain ⟨g,hg,f,t⟩ := (real.2 u).mp hu
    refine ⟨_,⟨x,hx,g,hg,u,⟨f,t⟩,agree,rfl⟩,fun _ ↦ rfl,fun i ↦ ?_⟩
    obtain ⟨z,hz,marks⟩ := t (L.k i)
    refine ⟨z,(findingRuralCompassWithApex_aux_inDevice L i z x).mpr ?_,(findingRuralCompassWithApex_aux_matchMarks L i z _).mpr marks⟩
    have eq : (fun e : deviceSet P.D (L.k i) ↦ x e.val.val) = fun e ↦ u e.val :=
      funext fun e ↦ agree _ (findingRuralCompassWithApex_aux_safe L e.property)
    exact Eq.mpr (congrArg (fun t ↦ (z,t) ∈ (P.D.device (L.k i)).rel) eq) hz
  rintro ⟨_,⟨x',hx',g,hg,u,word,agree,rfl⟩,ordinary,dev⟩
  have free (e) (he : L.tag e = none) : x' e = x e := ordinary ⟨e,he⟩
  let v (e : A.R) := x e.val - x' e.val
  have alt : u + v ∈ P.U := by
    apply (real.2 _).mpr
    refine ⟨g,hg,?_,?_⟩
    · intro e
      change g _ = u e.val + (x e.val.val - x' e.val.val)
      rw [free _ (findingRuralCompassWithApex_aux_untouched L _ e.property),sub_self,add_zero,word.1]
    intro i
    by_cases hi : i ∈ range L.k
    · obtain ⟨j,rfl⟩ := hi
      obtain ⟨z,hz,m⟩ := dev j
      refine ⟨z,?_,(findingRuralCompassWithApex_aux_matchMarks L j z _).mp m⟩
      have eq : (fun e : deviceSet P.D (L.k j) ↦ (u+v) e.val) = fun e ↦ x e.val.val := by
        funext e
        change u e.val + (x e.val.val - x' e.val.val) = x e.val.val
        rw [← agree _ (findingRuralCompassWithApex_aux_safe L e.property)]
        abel
      exact Eq.mpr (congrArg (fun t ↦ (z,t) ∈ (P.D.device (L.k j)).rel) eq)
        ((findingRuralCompassWithApex_aux_inDevice L j z x).mp hz)
    obtain ⟨z,hz,m⟩ := word.2 i
    refine ⟨z,?_,m⟩
    have eq : (fun e : deviceSet P.D i ↦ (u+v) e.val) = fun e ↦ u e.val := by
      funext e
      change u e.val + (x e.val.val - x' e.val.val) = u e.val
      rw [findingRuralCompassWithApex_aux_fix L x' x free i hi e,sub_self,add_zero]
    exact Eq.mpr (congrArg (fun t ↦ (z,t) ∈ (P.D.device i).rel) eq) hz
  have mem := (real.2 u).mpr ⟨g,hg,word⟩
  have diff : v ∈ P.U := by simpa using P.U.sub_mem alt mem
  have pin := hv.pin v diff (by
    intro e he
    have h : L.tag e.val = none := by
      cases eq : L.tag e.val with
      | none => rfl
      | some i => exact False.elim (findingRuralCompassWithApex_aux_safe L ((findingRuralCompassWithApex_aux_newTag L e i).mp eq) he)
    exact sub_eq_zero.mpr (free _ h).symm)
  obtain ⟨w,hw,zero,hw'⟩ := Shared.Binary.mem_sectionSpace.mp pin
  have eq : x = w+x' := by
    funext e
    rw [Pi.add_apply]
    by_cases he : e ∈ A.R
    · have h : w e = x e - x' e := congrFun hw' ⟨e,he⟩
      rw [h,sub_add_cancel]
    have h : w e = 0 := congrFun zero ⟨e,he⟩
    rw [h,zero_add]
    symm
    apply free
    cases t : L.tag e with
    | none => rfl
    | some i =>
      have hm : e ∈ L.tag ⁻¹' {some i} := t
      rw [L.group] at hm
      obtain ⟨z,_,rfl⟩ := hm
      exact False.elim (he z.property)
  rw [eq]
  exact V.add_mem hw hx'

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces deviceSet)

variable {p b α : ℕ} {A : Central p b α} {P : Pieces A}
  (L : findingRuralCompassWithApex_aux_list P) {V : BinarySpace A.E}

private def findingRuralCompassWithApex_aux_visible (P : Pieces A) : Set P.J :=
  {j | Disjoint (P.piece j) A.fringe}

private def findingRuralCompassWithApex_aux_pair (j : P.J) (y : findingRuralCompassWithApex_aux_labels L) :=
  (∃ e : {e // P.D.tag e = none}, j = P.D.coord (.inl e) ∧
    y = .inl ⟨e.val.val,findingRuralCompassWithApex_aux_untouched L _ e.property⟩) ∨
  (∃ m, j = findingRuralCompassWithApex_aux_source L m ∧ y = .inr m)

private theorem findingRuralCompassWithApex_aux_pairs (j : findingRuralCompassWithApex_aux_visible P) : ∃ y, findingRuralCompassWithApex_aux_pair L j.val y := by
  obtain ⟨j,hj⟩ := j
  change Disjoint (P.piece j) A.fringe at hj
  obtain ⟨s,rfl⟩ := P.D.coord.surjective j
  cases s with
  | inl e => exact ⟨_,.inl ⟨e,rfl,rfl⟩⟩
  | inr m =>
    obtain ⟨i,t⟩ := m
    simp only [PlaneWall.Pieces.piece,Equiv.symm_apply_apply] at hj
    obtain ⟨k,rfl⟩ := (L.selected i).mpr hj
    exact ⟨_,.inr ⟨⟨k,t⟩,rfl,rfl⟩⟩

private theorem findingRuralCompassWithApex_aux_one {j k : P.J} {y z : findingRuralCompassWithApex_aux_labels L}
    (hy : findingRuralCompassWithApex_aux_pair L j y) (hz : findingRuralCompassWithApex_aux_pair L k z) : j = k ↔ y = z := by
  rcases hy with ⟨e,rfl,rfl⟩|⟨⟨i,a⟩,rfl,rfl⟩ <;>
    rcases hz with ⟨f,rfl,rfl⟩|⟨⟨j,b⟩,rfl,rfl⟩
  · simp [Subtype.ext_iff]
  · simp [findingRuralCompassWithApex_aux_source]
  · simp [findingRuralCompassWithApex_aux_source]
  simp only [findingRuralCompassWithApex_aux_source,Sum.inr.injEq,Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    obtain rfl : i = j := L.k.injective (congrArg Sigma.fst h)
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)
  intro h
  obtain rfl : i = j := congrArg Sigma.fst h
  exact congrArg (Sigma.mk (L.k i)) (eq_of_heq (Sigma.mk.inj h).2)

def findingRuralCompassWithApex_aux_incl : findingRuralCompassWithApex_aux_visible P ↪ findingRuralCompassWithApex_aux_labels L :=
  ⟨fun j ↦ (findingRuralCompassWithApex_aux_pairs L j).choose,fun i j h ↦ Subtype.ext
    ((findingRuralCompassWithApex_aux_one L (findingRuralCompassWithApex_aux_pairs L i).choose_spec (findingRuralCompassWithApex_aux_pairs L j).choose_spec).mpr h)⟩

theorem findingRuralCompassWithApex_aux_show {x : Bits A.E} {g : Bits P.J} {u : Bits A.R}
    (word : findingRuralCompassWithApex_aux_word P u g) (agree : ∀ i ∉ A.fringe, x i.val = u i) (j : findingRuralCompassWithApex_aux_visible P) :
    findingRuralCompassWithApex_aux_record L x g (findingRuralCompassWithApex_aux_incl L j) = g j.val := by
  have h : findingRuralCompassWithApex_aux_pair L j.val (findingRuralCompassWithApex_aux_incl L j) := (findingRuralCompassWithApex_aux_pairs L j).choose_spec
  obtain ⟨j,hj⟩ := j
  change Disjoint (P.piece j) A.fringe at hj
  generalize findingRuralCompassWithApex_aux_incl L ⟨j,hj⟩ = y at h ⊢
  change findingRuralCompassWithApex_aux_pair L j y at h
  change findingRuralCompassWithApex_aux_record L x g y = g j
  rcases h with ⟨e,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · simp only [PlaneWall.Pieces.piece,Equiv.symm_apply_apply] at hj
    exact (agree _ (disjoint_left.mp hj rfl)).trans (word.1 e).symm
  rfl

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces deviceSet)

variable {p b α : ℕ} {A : Central p b α} {P : Pieces A}
  (L : findingRuralCompassWithApex_aux_list P) {V : BinarySpace A.E}

/-- A gradient supported on exposed coordinates has a lift that is zero
on the remaining physical coordinates. -/
private theorem findingRuralCompassWithApex_aux_supported (hv : findingRuralCompassWithApex_aux_local A P.U V) (g : Bits P.J) (hg : g ∈ P.bar)
    (small : support g ⊆ findingRuralCompassWithApex_aux_visible P) :
    ∃ y ∈ findingRuralCompassWithApex_aux_short L V, (∀ j, y (findingRuralCompassWithApex_aux_incl L j) = g j.val) ∧
      support y ⊆ range (findingRuralCompassWithApex_aux_incl L) := by
  obtain ⟨w,_,f,t⟩ := (P.image _).mp hg
  let B := {e : A.R | L.tag e.val ≠ none ∨ P.D.tag e = none ∧ e ∉ A.fringe}
  let u := B.indicator w
  have word : findingRuralCompassWithApex_aux_word P u g := by
    constructor
    · intro e
      by_cases h : e.val ∈ B
      · exact (f e).trans (indicator_of_mem h _).symm
      rw [show u e.val = 0 from indicator_of_notMem h _]
      by_contra ne
      have dis := small ne
      simp only [findingRuralCompassWithApex_aux_visible,mem_ofPred_eq,PlaneWall.Pieces.piece,Equiv.symm_apply_apply] at dis
      exact h (.inr ⟨e.property,disjoint_left.mp dis rfl⟩)
    intro i
    by_cases hi : i ∈ range L.k
    · obtain ⟨j,rfl⟩ := hi
      obtain ⟨m,z,hz,marks⟩ := t (L.k j)
      refine ⟨z,?_,marks⟩
      have eq : (fun e : deviceSet P.D (L.k j) ↦ u e.val) = fun e ↦ w e.val := by
        funext e
        exact indicator_of_mem (show e.val ∈ B from .inl (by
          rw [(findingRuralCompassWithApex_aux_newTag L _ _).mpr e.property]; simp)) _
      exact Eq.mpr (congrArg (fun x ↦ (z,x) ∈ (P.D.device (L.k j)).rel) eq)
        (((P.relation _).2 _ _).mpr ⟨m,hz⟩)
    refine ⟨0,?_,?_⟩
    · have eq : (fun e : deviceSet P.D i ↦ u e.val) = 0 := by
        funext e
        apply indicator_of_notMem
        rintro (h|⟨h,_⟩)
        · cases eq : L.tag e.val.val with
          | none => exact h eq
          | some j => exact hi ⟨j,Option.some.inj (((findingRuralCompassWithApex_aux_newTag L _ _).mp eq).symm.trans e.property)⟩
        exact (by cases h.symm.trans (show P.D.tag e.val = some i from e.property))
      exact Eq.mpr (congrArg (fun x ↦ (0,x) ∈ (P.D.device i).rel) eq) (P.D.device i).rel.zero_mem
    intro j
    rw [map_zero]
    by_contra ne
    have dis := small ne
    simp only [findingRuralCompassWithApex_aux_visible,mem_ofPred_eq,PlaneWall.Pieces.piece,Equiv.symm_apply_apply] at dis
    exact hi ((L.selected _).mpr dis)
  have hu : u ∈ P.U := ((apexDeviceCompression P).2.2 _).mpr ⟨g,hg,word⟩
  have pin := hv.pin u hu (by
    intro e he
    apply indicator_of_notMem
    rintro (h|⟨_,h⟩)
    · cases eq : L.tag e.val with
      | none => exact h eq
      | some i => exact findingRuralCompassWithApex_aux_safe L ((findingRuralCompassWithApex_aux_newTag L _ i).mp eq) he
    exact h he)
  obtain ⟨x,hx,off,eq⟩ := Shared.Binary.mem_sectionSpace.mp pin
  have agree (i : A.R) : x i.val = u i := congrFun eq i
  refine ⟨_,⟨x,hx,g,hg,u,word,fun i _ ↦ agree i,rfl⟩,findingRuralCompassWithApex_aux_show L word (fun i _ ↦ agree i),?_⟩
  have contains {j y} (pair : findingRuralCompassWithApex_aux_pair L j y) (hj : j ∈ findingRuralCompassWithApex_aux_visible P) :
      y ∈ range (findingRuralCompassWithApex_aux_incl L) :=
    ⟨⟨j,hj⟩,(findingRuralCompassWithApex_aux_one L (findingRuralCompassWithApex_aux_pairs L ⟨j,hj⟩).choose_spec pair).mp rfl⟩
  rintro (e|i) ne
  · change x e.val ≠ 0 at ne
    have hR : e.val ∈ A.R := by
      by_contra h
      exact ne (congrFun off ⟨e.val,h⟩)
    let i : A.R := ⟨e.val,hR⟩
    have hu : u i ≠ 0 := fun h ↦ ne ((agree i).trans h)
    obtain ⟨h,hs⟩ := (show i ∈ B from support_indicator_subset hu).resolve_left
      (fun h ↦ h e.property)
    let a : {e // P.D.tag e = none} := ⟨i,h⟩
    apply contains (j := P.D.coord (.inl a)) (.inl ⟨a,rfl,rfl⟩)
    simp only [findingRuralCompassWithApex_aux_visible,mem_ofPred_eq,PlaneWall.Pieces.piece,Equiv.symm_apply_apply]
    exact disjoint_singleton_left.mpr hs
  exact contains (.inr ⟨i,rfl,rfl⟩) (small ne)

end

section

open Set

variable {Y : Type}

theorem findingRuralCompassWithApex_aux_extra [Fintype Y] (V : BinarySpace Y) (G : Graph U E)
    (B : Set U) (q : E ↪ Y) (M : Bits U →ₗ[ZMod 2] Bits Y)
    (maps : ∀ a, M a ∈ V)
    (grad : ∀ a e, M a (q e) = G.gradient (ZMod 2) a e)
    (all : ∀ x ∈ V, ∃ a, ∀ e, x (q e) = G.gradient (ZMod 2) a e)
    (locality : ∀ a b, EqOn a b B → ∀ y ∉ range q, M a y = M b y)
    (const : ∀ c, M (fun _ ↦ c) = 0) :
    ∃ (F : Type) (_ : Fintype F) (l : E ⊕ F ≃ Y),
      (∀ e, l (.inl e) = q e) ∧ extraReadings V G B l := by
  let F := ↥((range q)ᶜ)
  let r := (read (ZMod 2) (Subtype.val : F → Y))
  let l : E ⊕ F ≃ Y := (Equiv.sumCongr (Equiv.ofInjective q q.injective)
    (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  refine ⟨F,inferInstance,l,fun _ ↦ rfl,r.comp M,(V ⊓ LinearMap.ker (read (ZMod 2) q)).map r,
    fun a b h ↦ funext fun y ↦ locality _ _ h _ y.property,?_,?_⟩
  · intro c
    rw [LinearMap.comp_apply,const,map_zero]
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := all _ hx
    refine ⟨a,ha,x - M a,⟨V.sub_mem hx (maps a),LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    exact funext fun e ↦ sub_eq_zero.mpr ((ha e).trans (grad a e).symm)
  rintro ⟨a,ha,z,⟨hz,zero⟩,h⟩
  have eq : x = z + M a := by
    funext y
    obtain ⟨e,rfl⟩ := l.surjective y
    cases e with
    | inl e =>
      have h0 : z (q e) = 0 := congrFun (LinearMap.mem_ker.mp zero) e
      change x (l (.inl e)) = z (q e) + M a (q e)
      rw [ha,h0,zero_add,grad]
    | inr i => exact (sub_eq_iff_eq_add.mp (congrFun h i).symm)
  exact eq.symm ▸ V.add_mem hz (maps a)

/-- Coordinate equations and an arbitrary set of potential pins. -/
private def findingRuralCompassWithApex_aux_joint (W : BinarySpace Y) (G : PlaneWall.Graph U J)
    (C : Set J) (f : C ↪ Y) : Submodule (ZMod 2) (Bits U × Bits Y) where
  carrier := {p | p.2 ∈ W ∧ ∀ j : C, p.2 (f j) = PlaneWall.gradient G p.1 j.val}
  zero_mem' := ⟨W.zero_mem,fun _ ↦ (congrFun (map_zero (PlaneWall.gradient G)) _).symm⟩
  add_mem' := by
    rintro a b ⟨ha,fa⟩ ⟨hb,fb⟩
    refine ⟨W.add_mem ha hb,fun j ↦ ?_⟩
    exact (congrArg₂ (· + ·) (fa j) (fb j)).trans
      (congrFun (map_add (PlaneWall.gradient G) _ _) _).symm
  smul_mem' := by
    rintro c a ⟨ha,fa⟩
    refine ⟨W.smul_mem c ha,fun j ↦ ?_⟩
    exact (congrArg (c • ·) (fa j)).trans (congrFun (map_smul (PlaneWall.gradient G) _ _) _).symm

private theorem findingRuralCompassWithApex_aux_restrict [Fintype U] [Fintype Y]
    (W : BinarySpace Y) (G : PlaneWall.Graph U J) (C : Set J) (f : C ↪ Y)
    (projects : ∀ y ∈ W, ∃ a, ∀ j : C, y (f j) = PlaneWall.gradient G a j.val) (X : Set U) :
    ∃ V : BinarySpace Y, dist W V ≤ X.ncard ∧ ∀ y, y ∈ V ↔ y ∈ W ∧
      ∃ a, (∀ u ∈ X, a u = 0) ∧ ∀ j : C, y (f j) = PlaneWall.gradient G a j.val := by
  let R := findingRuralCompassWithApex_aux_joint W G C f
  let π := (LinearMap.snd (ZMod 2) (Bits U) (Bits Y)).comp R.subtype
  let ρ := (read (ZMod 2) (Subtype.val : X → U)).comp
    ((LinearMap.fst (ZMod 2) (Bits U) (Bits Y)).comp R.subtype)
  let V := (LinearMap.ker ρ).map π
  have mem (y) : y ∈ V ↔ y ∈ W ∧
      ∃ a, (∀ u ∈ X, a u = 0) ∧ ∀ j : C, y (f j) = PlaneWall.gradient G a j.val := by
    constructor
    · rintro ⟨⟨⟨a,y⟩,hy⟩,h,rfl⟩
      exact ⟨hy.1,a,fun u hu ↦ congrFun (LinearMap.mem_ker.mp h) ⟨u,hu⟩,hy.2⟩
    rintro ⟨hy,a,ha,g⟩
    exact ⟨⟨(a,y),hy,g⟩,LinearMap.mem_ker.mpr (funext fun i ↦ ha _ i.property),rfl⟩
  refine ⟨V,?_,mem⟩
  have eq : (⊤ : Submodule (ZMod 2) R).map π = W := by
    ext y
    constructor
    · rintro ⟨p,_,rfl⟩
      exact p.property.1
    intro hy
    obtain ⟨a,ha⟩ := projects _ hy
    exact ⟨⟨(a,y),hy,ha⟩,trivial,rfl⟩
  rw [dist_eq,← eq]
  apply (Shared.Binary.distance_map_le _ _ π).trans
  rw [Shared.Binary.distance_comm,Shared.Binary.distance_of_le le_top,
    finrank_top]
  have bnd := Submodule.finrank_le (LinearMap.range ρ)
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bnd
  have sum := ρ.finrank_range_add_finrank_ker
  omega

end

section

open Set
open PlaneWall (gradient induced)

variable {W : Type} {G : PlaneWall.Graph W J} {Γ : Graph U E}
  {X D B C : Set W}

private def findingRuralCompassWithApex_aux_focus (v : U → W) : Bits (Option U) →ₗ[ZMod 2] Bits W :=
  LinearMap.pi fun w ↦ if h : ∃ u, v u = w then
    (LinearMap.proj (some h.choose) : Bits (Option U) →ₗ[ZMod 2] ZMod 2) -
      (LinearMap.proj none : Bits (Option U) →ₗ[ZMod 2] ZMod 2) else 0

private theorem findingRuralCompassWithApex_aux_atV {v : U → W} (hi : Injective v) (a : Bits (Option U)) (x : U) :
    findingRuralCompassWithApex_aux_focus v a (v x) = a (some x) - a none := by
  have h : ∃ u, v u = v x := ⟨x,rfl⟩
  simp [findingRuralCompassWithApex_aux_focus,h,hi h.choose_spec]

private theorem findingRuralCompassWithApex_aux_beyond {v : U → W} (a : Bits (Option U)) {w : W} (h : w ∉ range v) :
    findingRuralCompassWithApex_aux_focus v a w = 0 := by
  change ¬ ∃ u, v u = w at h
  simp [findingRuralCompassWithApex_aux_focus,h]

private theorem findingRuralCompassWithApex_aux_const (v : U → W) (c : ZMod 2) :
    findingRuralCompassWithApex_aux_focus v (fun _ ↦ c) = 0 := by
  funext w
  by_cases h : ∃ u, v u = w
  · simp [findingRuralCompassWithApex_aux_focus,h]
  exact findingRuralCompassWithApex_aux_beyond _ h

private def findingRuralCompassWithApex_aux_cone (G : PlaneWall.Graph W J) (D X : Set W) :=
  {e | ∃ b, G e b ∈ D ∧ G e (!b) ∈ X}

private theorem findingRuralCompassWithApex_aux_ports [Fintype J] (G : PlaneWall.Graph W J) (X D B : Set W)
    (apart : Disjoint D X) (Z : Set J)
    (incident : ∀ e, (range (G e) ∩ D).Nonempty → e ∈ Z)
    (behind : ∀ e ∈ induced G univ Xᶜ, ∀ b, G e b ∈ D → G e b ∉ B → G e (!b) ∈ D)
    (R : apexCompasses_aux_copy G D (induced G (induced G univ Xᶜ) D) Γ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → U) (q : E ⊕ I ↪ Z),
      (∀ a : Bits W, (∀ u ∈ X, a u = 0) → ∃ z, ∀ i, gradient G a (q i).val =
        (addApex Γ v).gradient (ZMod 2) z i) ∧
      (∀ a i, gradient G (findingRuralCompassWithApex_aux_focus R.v a) (q i).val =
        (addApex Γ v).gradient (ZMod 2) a i) ∧
      (∀ a, support (gradient G (findingRuralCompassWithApex_aux_focus R.v a)) ⊆ Z) ∧
      (∀ a b, EqOn a b (insert none (some '' (R.v ⁻¹' B))) →
        ∀ e : Z, e ∉ range q → gradient G (findingRuralCompassWithApex_aux_focus R.v a) e.val =
          gradient G (findingRuralCompassWithApex_aux_focus R.v b) e.val) := by
  let I := findingRuralCompassWithApex_aux_cone G D X
  have endpt (i : I) : ∃ (u : U) (b : Bool), G i.val b = R.v u ∧ G i.val (!b) ∈ X := by
    obtain ⟨b,h,k⟩ := i.property
    obtain ⟨u,hu⟩ := R.vertices.symm.subset h
    exact ⟨u,b,hu.symm,k⟩
  choose v side hv using endpt
  have here (u) : R.v u ∈ D := R.vertices.subset (mem_range_self _)
  have old (e) : R.e e ∈ Z := incident _ ⟨_,mem_range_self false,
    (R.tail _).symm ▸ here (Γ.tail e)⟩
  have new (i : I) : i.val ∈ Z := incident _ ⟨_,mem_range_self (side i),
    (hv i).1.symm ▸ here (v i)⟩
  let f : E ⊕ I → Z := Sum.elim (fun e ↦ ⟨_,old e⟩) (fun i ↦ ⟨_,new i⟩)
  have diff (e) (i : I) : R.e e ≠ i.val := by
    intro eq
    have t := (R.edges.subset (mem_range_self e)).1.2
    rw [eq] at t
    exact t (mem_range_self (!side i)) (hv i).2
  have inj : Injective f := by
    rintro (e|i) (e'|j) eq
    · exact congrArg Sum.inl (R.einj (congrArg Subtype.val eq))
    · exact (diff e j (congrArg Subtype.val eq)).elim
    · exact (diff e' i (congrArg Subtype.val eq.symm)).elim
    have same := congrArg Subtype.val eq
    exact congrArg Sum.inr (Subtype.ext same)
  let q : E ⊕ I ↪ Z := ⟨f,inj⟩
  have readCone (a : Bits W) (ha : ∀ u ∈ X, a u = 0) (i : I) :
      gradient G a i.val = a (R.v (v i)) := by
    obtain ⟨l,r⟩ := hv i
    have h := ha _ r
    change a (G i.val true) - a (G i.val false) = _
    cases eq : side i <;> simp only [eq,Bool.not_false,Bool.not_true] at l h <;>
      rw [l,h] <;> simp [CharTwo.neg_eq]
  have far (a) (w) (hw : w ∈ X) : findingRuralCompassWithApex_aux_focus R.v a w = 0 := by
    apply findingRuralCompassWithApex_aux_beyond
    rw [R.vertices]
    exact fun h ↦ disjoint_left.mp apart h hw
  refine ⟨I,inferInstance,v,q,?_,?_,?_,?_⟩
  · intro a ha
    refine ⟨fun i ↦ i.elim 0 (a ∘ R.v),?_⟩
    rintro (e|i)
    · change a (G (R.e e) true) - a (G (R.e e) false) = a (R.v (Γ.head e)) - a (R.v (Γ.tail e))
      rw [R.head,R.tail]
    change gradient G a i.val = a (R.v (v i)) - 0
    rw [readCone _ ha,sub_zero]
  · intro a
    rintro (e|i)
    · change findingRuralCompassWithApex_aux_focus R.v a (G (R.e e) true) - findingRuralCompassWithApex_aux_focus R.v a (G (R.e e) false) =
        a (some (Γ.head e)) - a (some (Γ.tail e))
      rw [R.head,R.tail,findingRuralCompassWithApex_aux_atV R.vinj,findingRuralCompassWithApex_aux_atV R.vinj]
      abel
    change gradient G _ i.val = a (some (v i)) - a none
    rw [readCone _ (far a),findingRuralCompassWithApex_aux_atV R.vinj]
  · intro a e he
    apply incident
    by_contra no
    have off (b) : G e b ∉ range R.v := fun h ↦ no ⟨_,mem_range_self b,R.vertices.subset h⟩
    apply he
    change findingRuralCompassWithApex_aux_focus R.v a (G e true) - findingRuralCompassWithApex_aux_focus R.v a (G e false) = 0
    rw [findingRuralCompassWithApex_aux_beyond _ (off true),findingRuralCompassWithApex_aux_beyond _ (off false),sub_self]
  intro a b eq e extra
  have same (c) : findingRuralCompassWithApex_aux_focus R.v a (G e.val c) = findingRuralCompassWithApex_aux_focus R.v b (G e.val c) := by
    by_cases mem : G e.val c ∈ range R.v
    swap
    · rw [findingRuralCompassWithApex_aux_beyond _ mem,findingRuralCompassWithApex_aux_beyond _ mem]
    have hD := R.vertices.subset mem
    have hB : G e.val c ∈ B := by
      by_contra off
      apply extra
      by_cases hx : G e.val (!c) ∈ X
      · exact ⟨.inr ⟨e.val,c,hD,hx⟩,rfl⟩
      have ends {Z' : Set W} (l : G e.val c ∈ Z') (r : G e.val (!c) ∈ Z') :
          range (G e.val) ⊆ Z' := by
        rintro _ ⟨d,rfl⟩
        rcases (show d = c ∨ d = !c by cases d <;> cases c <;> simp) with rfl|rfl
        · exact l
        exact r
      have rem : e.val ∈ induced G univ Xᶜ :=
        ⟨trivial,ends (disjoint_left.mp apart hD) hx⟩
      obtain ⟨i,hi⟩ := R.edges.symm.subset ⟨rem,ends hD (behind _ rem c hD off)⟩
      exact ⟨.inl i,Subtype.ext hi⟩
    obtain ⟨i,hi⟩ := mem
    rw [← hi,findingRuralCompassWithApex_aux_atV R.vinj,findingRuralCompassWithApex_aux_atV R.vinj,eq (show some i ∈ insert none (some '' (R.v ⁻¹' B))
      from .inr ⟨i,show R.v i ∈ B from hi.symm ▸ hB,rfl⟩),eq (mem_insert _ _)]
  exact congrArg₂ (· - ·) (same true) (same false)

end

section

open Set
open PlaneWall (induced gradient)

variable {Y W : Type}

def findingRuralCompassWithApex_aux_put (r : I ↪ Y) : Bits I →ₗ[ZMod 2] Bits Y :=
  LinearMap.pi fun y ↦ if h : ∃ i, r i = y then
    (LinearMap.proj h.choose : Bits I →ₗ[ZMod 2] ZMod 2) else 0

theorem findingRuralCompassWithApex_aux_putHere (r : I ↪ Y) (x : Bits I) (i : I) :
    findingRuralCompassWithApex_aux_put r x (r i) = x i := by
  simp [findingRuralCompassWithApex_aux_put]

private theorem findingRuralCompassWithApex_aux_putOff (r : I ↪ Y) (x : Bits I) {y} (hy : y ∉ range r) :
    findingRuralCompassWithApex_aux_put r x y = 0 := by
  change ¬ ∃ i, r i = y at hy
  simp [findingRuralCompassWithApex_aux_put,hy]

private theorem findingRuralCompassWithApex_aux_apex [Fintype Y] [Fintype W] [Fintype J]
    (V : BinarySpace Y) (G : PlaneWall.Graph W J) (C : Set J) (f : C ↪ Y)
    (projects : ∀ y ∈ V, ∃ a, ∀ j : C, y (f j) = gradient G a j.val)
    (lifts : ∀ a, support (gradient G a) ⊆ C →
      ∃ y ∈ V, (∀ j, y (f j) = gradient G a j.val) ∧ support y ⊆ range f)
    (X : Set W) (H : PlaneWall.Wall G) (full : H.omitted = ∅) (ord : H.h = h+1)
    (even : 2 ≤ h ∧ Even h) (avoid : Disjoint H.vertices X)
    (flat : H.Flat (induced G univ Xᶜ))
    (incident : ∀ e, (range (G e) ∩ H.compass (induced G univ Xᶜ)).Nonempty → e ∈ C) :
    ∃ V' : BinarySpace Y, dist V V' ≤ X.ncard ∧ RuralCompass V' h := by
  let S := induced G univ Xᶜ
  let D := H.compass S
  have step : H.edges ⊆ S := fun e he ↦
    ⟨trivial,fun _ hv ↦ disjoint_left.mp avoid (.inr (mem_iUnion₂.mpr ⟨e,he,hv⟩))⟩
  have dis : Disjoint D X := by
    apply disjoint_left.mpr
    rintro w (hw|⟨u,hu,path⟩)
    · exact disjoint_left.mp avoid (apexCompasses_aux_rim H hw)
    apply apexCompasses_aux_walk path (fun v ↦ v ∉ X) (disjoint_left.mp avoid hu.1)
    exact fun _ _ _ _ _ e he b _ eq _ ↦ he.2 ⟨_,eq⟩
  have behind (e) (he : e ∈ S) (b) (mem : G e b ∈ D) (off : G e b ∉ H.perimeter) :
      G e (!b) ∈ D := by
    by_cases h : G e (!b) ∈ H.perimeter
    · exact .inl h
    exact apexCompasses_aux_extend mem off h he rfl rfl
  obtain ⟨u,m,Γ,R,K,c,Z,comp,corners,rural,rim,_⟩ := numberedCompass H full ord even step flat
  obtain ⟨I,fin,v,q,restrict,extend,small,depends⟩ :=
    findingRuralCompassWithApex_aux_ports G X D H.perimeter dis C incident behind R
  obtain ⟨V',bound,mem⟩ := findingRuralCompassWithApex_aux_restrict V G C f projects X
  let M := (findingRuralCompassWithApex_aux_put f).comp ((read (ZMod 2) (Subtype.val : C → J)).comp
    ((gradient G).comp (findingRuralCompassWithApex_aux_focus R.v)))
  have readM (a) (i) : M a (f i) = gradient G (findingRuralCompassWithApex_aux_focus R.v a) i.val :=
    findingRuralCompassWithApex_aux_putHere f _ i
  have maps (a) : M a ∈ V' := by
    apply (mem _).mpr
    refine ⟨?_,_,fun w hw ↦ findingRuralCompassWithApex_aux_beyond a ?_,readM _⟩
    · obtain ⟨y,hy,eq,sub⟩ := lifts _ (small a)
      have same : M a = y := by
        funext j
        by_cases hj : j ∈ range f
        · obtain ⟨i,rfl⟩ := hj
          exact (readM a i).trans (eq i).symm
        exact (findingRuralCompassWithApex_aux_putOff f _ hj).trans (not_ne_iff.mp (fun ne ↦ hj (sub ne))).symm
      exact same.symm ▸ hy
    rw [R.vertices]
    exact fun h ↦ disjoint_left.mp dis h hw
  have which (a) (i) :
      M a ((q.trans f) i) = (addApex Γ v).gradient (ZMod 2) a i :=
    (readM a _).trans (extend a i)
  have all (y) (hy : y ∈ V') :
      ∃ a, ∀ i, y ((q.trans f) i) = (addApex Γ v).gradient (ZMod 2) a i := by
    obtain ⟨_,a,ha,eq⟩ := (mem y).mp hy
    obtain ⟨z,hz⟩ := restrict a ha
    exact ⟨z,fun i ↦ (eq _).trans (hz i)⟩
  have locality (a b) (he : EqOn a b (insert none (some '' K.rim))) (j)
      (hj : j ∉ range (q.trans f)) : M a j = M b j := by
    rw [rim] at he
    by_cases e : j ∈ range f
    · obtain ⟨i,rfl⟩ := e
      have off : i ∉ range q := by rintro ⟨k,rfl⟩; exact hj ⟨k,rfl⟩
      exact (readM a i).trans ((depends a b he i off).trans (readM b i).symm)
    exact (findingRuralCompassWithApex_aux_putOff _ _ e).trans (findingRuralCompassWithApex_aux_putOff _ _ e).symm
  obtain ⟨F,ff,l,_,extra⟩ := findingRuralCompassWithApex_aux_extra V' _ _ _ M maps which all locality
    (fun c ↦ by simp [M,findingRuralCompassWithApex_aux_const])
  exact ⟨V',bound,Fin u,Fin m,I,F,inferInstance,inferInstance,fin,ff,Γ,K,c,Z,v,l,
    comp,corners,rural,extra⟩

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces Supports FlatWalls deviceSet gradient)

variable {p b α p' : ℕ} {A : Central p b α} {P : Pieces A} {S : Supports P p'}

theorem findingRuralCompassWithApex_aux_finish {F : FlatWalls S} {pol : Bool} {j : Fin 4}
    (hu : P.U = if pol then dual A.checkV else A.checkV)
    (ready : findingRuralCompassWithApex_aux_ready F j) : findingRuralCompassWithApex_aux_output F pol := by
  obtain ⟨V,near,hv⟩ := findingRuralCompassWithApex_aux_polar A P pol hu
  obtain ⟨L⟩ := findingRuralCompassWithApex_aux_listed P
  let _ (i : Fin L.m) : Fintype ↥(P.D.device (L.k i)).marks :=
    Fintype.ofInjective (fun z : (P.D.device (L.k i)).marks ↦
      (z.val : (Fin 2 → ZMod 2) → ZMod 2)) (DFunLike.coe_injective.comp Subtype.val_injective)
  let _ : Fintype (findingRuralCompassWithApex_aux_labels L) := by unfold findingRuralCompassWithApex_aux_labels findingRuralCompassWithApex_aux_marks; infer_instance
  have projects (y) (hy : y ∈ findingRuralCompassWithApex_aux_short L V) :
      ∃ a, ∀ i, y (findingRuralCompassWithApex_aux_incl L i) = gradient S.Γ a i.val := by
    obtain ⟨x,_,g,hg,u,word,h,rfl⟩ := hy
    rw [S.represents] at hg
    obtain ⟨a,rfl⟩ := hg
    exact ⟨a,findingRuralCompassWithApex_aux_show L word h⟩
  obtain ⟨⟨flat,_,inside,inc⟩,fringe,border⟩ := ready
  have incident (e) (he : (range (S.Γ e) ∩ (F.H j).compass F.remaining).Nonempty) :
      e ∈ findingRuralCompassWithApex_aux_visible P := by
    have inner : P.piece e ∈ P.inner F.bandA := inc e he
    apply disjoint_left.mpr
    intro x hx hfr
    obtain ⟨v,he,hD⟩ := he
    have out := fringe _ inner.1.1 ⟨x,hx,hfr⟩
    exact (inside hD).2 (border ⟨(inside hD).1,mem_iUnion₂.mpr ⟨e,out,he⟩⟩)
  obtain ⟨ord,_,sub⟩ := F.sub j
  obtain ⟨V',bound,rural⟩ := findingRuralCompassWithApex_aux_apex (findingRuralCompassWithApex_aux_short L V) S.Γ (findingRuralCompassWithApex_aux_visible P)
    (findingRuralCompassWithApex_aux_incl L) projects (fun a h ↦ findingRuralCompassWithApex_aux_supported L hv _ (by rw [S.represents]; exact ⟨a,rfl⟩) h)
    F.X (F.H j) sub.1 ord F.even (F.avoids j) flat incident
  exact ⟨_,inferInstance,V,findingRuralCompassWithApex_aux_compression L,_,V',near,findingRuralCompassWithApex_aux_realizes L hv,
    bound.trans_lt F.small,rural,fun i ↦ ⟨L.k i,L.group i⟩⟩

end
end GroupOptimization.DeltaModularIP.Disk
end

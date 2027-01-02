import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BricksInRectangles
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ConnectivityOfRegionHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.DualProjectionRank
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ElementaryInComponent
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ExposedLinearFormsHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.IndependenceAcrossAnnulusHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.SplitsAndComponents

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Clique.Pasting (dot_eq dot_cut)
open Shared.QuotientDevice (block_iff)

variable {p b α : ℕ} {A : Central p b α} {D : Set A.R}

/-- A split permits masking a word supported on the retained coordinates and
extending the resulting restriction back to the central space. -/
private def connectivityOfRegion_aux_mask (A : Central p b α) (D : Set A.R) (S : Set A.E) :=
  ∀ x ∈ A.checkV, support x ⊆ D → ∃ y ∈ A.checkV,
    ∀ e : A.R, e ∈ D → y e = S.indicator (A.extend x) e.val

private theorem connectivityOfRegion_aux_move (V : BinarySpace A.R)
    (pol : V = A.checkV ∨ V = dual A.checkV) (S : Set A.E)
    (split : Splits (proj V D) {e : D | e.val.val ∈ S}) :
    connectivityOfRegion_aux_mask A D S := by
  intro x hx sub
  let Z := {e : A.R | e.val ∈ S}
  have same (e : A.R) : Z.indicator x e = S.indicator (A.extend x) e.val := by
    by_cases h : e.val ∈ S <;> simp [Z,h,Central.extend,e.property]
  rcases pol with rfl | rfl
  · obtain ⟨y,hy,he⟩ := (exposedLinearForms_aux_split _ _).mp split
      (read (ZMod 2) (Subtype.val : D → A.R) x) ⟨x,hx,rfl⟩
    refine ⟨y,hy,fun e h ↦ ?_⟩
    rw [← same]
    have eq := congrFun he ⟨e,h⟩
    simpa only [Z,Set.indicator,Set.mem_ofPred_eq,read,LinearMap.coe_mk,AddHom.coe_mk] using eq
  have sp := ((splitsAndComponents _).1 _ split).1
  rw [(dualProjectionRank (dual A.checkV) D).1,dual_eq,dual_eq,
    Shared.Binary.dual_dual] at sp
  have hc := (exposedLinearForms_aux_split _ _).mp sp
  have inc : D.indicator x ∈ A.checkV := by rw [Shared.Relations.Splitting.keep sub]; exact hx
  have hs := hc _ ((block_iff _ _ _).mpr inc)
  have mem : D.indicator (Z.indicator x) ∈ A.checkV := by
    apply (block_iff _ _ _).mp
    have eq : Shared.Binary.restrictCoords (ZMod 2) D (Z.indicator x) =
        {e : D | e.val.val ∈ S}.indicator (Shared.Binary.restrictCoords (ZMod 2) D x) := by
      funext i
      simp [Z,Set.indicator]
    rw [eq]
    exact hs
  exact ⟨_,mem,fun e h ↦ (Set.indicator_of_mem h _).trans (same e)⟩

private theorem connectivityOfRegion_aux_word (A : Central p b α) {D : Set A.R} (W : Set Point)
    (a : A.Vtx → ZMod 2) (sub : support a ⊆ connectivityOfRegion_aux_owned A W)
    (x : A.R → ZMod 2) (hx : independenceAcrossAnnulus_aux_reads A x a)
    (keep : ∀ e : A.R, (A.loc e ∩ W).Nonempty → e ∈ D)
    {S : Set A.E} (mask : connectivityOfRegion_aux_mask A D S) :
    ∃ y b, independenceAcrossAnnulus_aux_reads A y b ∧
      ∀ e : A.R, (A.loc e ∩ W).Nonempty → A.extend y e.val = S.indicator (A.extend x) e.val := by
  let T := {e : A.R | (A.loc e ∩ W).Nonempty}
  have trunc : T.indicator x ∈ A.checkV := by
    apply independenceAcrossAnnulus_aux_paste A _ a
    intro e
    by_cases he : e ∈ T
    · refine ⟨x,a,hx,fun f hf ↦ Set.indicator_of_mem ?_ _,Set.eqOn_refl _ _⟩
      change (A.loc f ∩ W).Nonempty
      rw [hf]
      exact he
    refine ⟨0,0,independenceAcrossAnnulus_aux_zero A,?_,?_⟩
    · intro f hf
      exact Set.indicator_of_notMem (show f ∉ T by unfold T; rw [Set.mem_ofPred_eq,hf]; exact he) _
    intro v hv
    obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
    by_contra h
    obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp (sub (show v ∈ support a from h))
    exact he ⟨u,hu,(independenceAcrossAnnulus_aux_owns _ hv hw').symm ▸ hw⟩
  have bound : T ⊆ D := fun e h ↦ keep e h
  obtain ⟨y,hy,eq⟩ := mask _ trunc (Set.support_indicator_subset.trans bound)
  obtain ⟨b,hb⟩ := (independenceAcrossAnnulus_aux_mem A _).mp hy
  refine ⟨y,b,hb,fun e he ↦ ?_⟩
  have h : e ∈ T := he
  by_cases hs : e.val ∈ S <;> simpa [Central.extend,e.property,hs,h] using eq e (keep e he)

private theorem connectivityOfRegion_aux_brick (A : Central p b α) {D : Set A.R} (W : Set Point)
    (keep : ∀ e : A.R, (A.loc e ∩ W).Nonempty → e ∈ D)
    {S : Set A.E} (mask : connectivityOfRegion_aux_mask A D S)
    (j : Brick A.Hc.h) (hj : brickSites j ⊆ W) (i : A.E) (hi : i ∈ A.Hc.brick j) (off : i ∉ S) :
    Disjoint (A.Hc.brick j) S := by
  let B := A.Hc.brick j
  let z := B.indicator (1 : A.E → ZMod 2)
  have inc : B ⊆ A.Hc.edges := by
    intro e he
    obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
    exact Set.mem_iUnion₂.mpr ⟨l,hl.1,hp⟩
  have endsB : ends A.G B ⊆ connectivityOfRegion_aux_owned A W := by
    intro v hv
    obtain ⟨e,he,hv⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
    let f : A.R := ⟨e,.inl (inc he)⟩
    obtain ⟨u,hu,ho⟩ := Set.mem_iUnion₂.mp (((apexLocality A f).1 (inc he)).1 hv)
    rw [independenceAcrossAnnulus_aux_link A hp] at hu
    have hw : u ∈ W := by
      rcases hu with rfl|h
      · exact hj hl.2.1
      rw [Set.mem_singleton_iff] at h
      rw [h]; exact hj hl.2.2
    exact Set.mem_iUnion₂.mpr ⟨u,hw,ho⟩
  have cycles := mixedBricks_aux_cut A.Hc A.subwall.1
  -- On the brick the induced split preserves all restrictions of gradients.
  let J := (Subtype.val : B → A.E) ⁻¹' S
  have split : Splits (proj (cut A.G) B) J := by
    apply (exposedLinearForms_aux_split _ _).mpr
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    let a' := (ends A.G B).indicator a
    obtain ⟨x,hx⟩ := independenceAcrossAnnulus_aux_solve A a'
    obtain ⟨y,b,hy,eq⟩ := connectivityOfRegion_aux_word A W a'
      (Set.support_indicator_subset.trans endsB) x hx keep mask
    have same : Set.EqOn (S.indicator (PlaneWall.gradient A.G a)) (PlaneWall.gradient A.G b) B := by
      intro e he
      obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
      let f : A.R := ⟨e,.inl (inc he)⟩
      have touch : (A.loc f ∩ W).Nonempty := ⟨l.1,.inl ⟨l,hl.1,hp,by simp⟩,hj hl.2.1⟩
      have ha (t : Bool) : a' (A.G e t) = a (A.G e t) :=
        Set.indicator_of_mem (show A.G e t ∈ ends A.G B from Set.mem_iUnion₂.mpr ⟨e,he,t,rfl⟩) _
      have val (u) : A.extend u e = u f := by simp [Central.extend,show e ∈ A.R from f.property,f]
      have h := eq f touch
      change A.extend y e = S.indicator (A.extend x) e at h
      rw [val,hy.1 _ (inc he)] at h
      rw [h]
      by_cases hm : e ∈ S
      · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm,val,hx.1 _ (inc he)]
        exact congrArg₂ (· - ·) (ha true).symm (ha false).symm
      rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem hm]
    refine ⟨_,⟨b,rfl⟩,?_⟩
    funext f
    exact (same f.property).symm.trans (by simp [J,Set.indicator,read])
  -- The full brick is elementary in the dual of the projected cut space.
  have elementary : Elementary (dual (proj (cut A.G) B)) (1 : B → ZMod 2) := by
    rw [(dualProjectionRank _ B).1,sect_eq]
    refine ⟨Shared.Binary.mem_sectionSpace.mpr ⟨z,cycles.sum j,?_,?_⟩,?_,?_⟩
    · exact funext fun f ↦ Set.indicator_of_notMem f.property _
    · exact funext fun f ↦ Set.indicator_of_mem f.property _
    · exact fun eq ↦ one_ne_zero (congrFun eq ⟨i,hi⟩)
    intro y hy yn _ f _
    obtain ⟨w,hw,offB,rfl⟩ := Shared.Binary.mem_sectionSpace.mp hy
    have sub : support w ⊆ B := by
      intro e he
      by_contra no
      exact he (congrFun offB ⟨e,no⟩)
    obtain ⟨g,hg⟩ := Function.ne_iff.mp yn
    have eq := cycles.flat j w hw (fun e he ↦ ⟨j,rfl,sub he⟩)
      g.val g.property f.val f.property
    exact fun h ↦ hg (eq.trans h)
  obtain ⟨C,hC,sub⟩ := elementaryInComponent _ _ elementary
  have all (f : B) : f ∈ C := sub (show (1 : B → ZMod 2) f ≠ 0 from one_ne_zero)
  have closed := (exposedLinearForms_aux_split _ _).mp ((splitsAndComponents _).1 J split).1
  apply Set.disjoint_left.mpr
  intro e he hm
  have eq : C ∩ J = C := by
    apply hC.2.2 _ Set.inter_subset_left ⟨⟨e,he⟩,all _,hm⟩
    intro x hx
    rw [← Set.indicator_indicator]
    exact hC.2.1 _ (closed _ hx)
  exact off (show (⟨i,hi⟩ : B) ∈ C ∩ J from eq.symm.subset (all _)).2

private def connectivityOfRegion_aux_partner (A : Central p b α) (L : Set Point) (u : Point) :=
  (∀ Q ∈ A.retained, ∀ z ∈ A.T, support z ⊆ Q → A.P z (A.H.vertex A.o) = 0) ∨
  ∃ Q ∈ A.retained, A.H.vertex A.o ∈ readsPart A.T A.P Q ∧
    ∀ e : A.R, e.val ∈ Q → A.loc e ⊆ L ∧ u ∉ A.loc e

private structure connectivityOfRegion_aux_area (A : Central p b α) (W L M : Set Point) : Prop where
  larger : Rectangular A.Hc.h W
  core : Rectangular A.Hc.h L
  sub : L ⊆ W
  margin : ∀ u ∈ L, ∀ v ∈ sites A.Hc.h \ W, 5 ≤ ‖coord u - coord v‖
  near : ∀ u ∈ M, ∀ v ∈ sites A.Hc.h, ‖coord v - coord u‖ ≤ (α : ℝ) → v ∈ L
  partner : ∀ u ∈ M, connectivityOfRegion_aux_partner A L u

private def connectivityOfRegion_aux_edges (A : Central p b α) (L : Set Point) :=
  {e ∈ A.Hc.edges | (A.Hc.location e ∩ L).Nonempty}

variable {W L M : Set Point}

private theorem connectivityOfRegion_aux_chain (area : connectivityOfRegion_aux_area A W L M)
    (keep : ∀ e : A.R, (A.loc e ∩ W).Nonempty → e ∈ D) :
    ∃ i : D, ∀ S, connectivityOfRegion_aux_mask A D S → i.val.val ∉ S →
      Disjoint (connectivityOfRegion_aux_edges A L) S := by
  let B := {j : Brick A.Hc.h | brickSites j ⊆ W}
  obtain ⟨_,_,⟨j,hj⟩,conn,cover⟩ := bricksInRectangles A.Hc A.subwall.1 W area.larger
  obtain ⟨e,he⟩ := (mixedBricks_aux_subdivision A.Hc A.subwall.1).1.live j
  obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
  let i : A.R := ⟨e,.inl (Set.mem_iUnion₂.mpr ⟨l,hl.1,hp⟩)⟩
  have hi : i ∈ D := keep i ⟨l.1,.inl ⟨l,hl.1,hp,by simp⟩,hj hl.2.1⟩
  refine ⟨⟨i,hi⟩,fun S mask off ↦ ?_⟩
  have all (k : B) : Disjoint (A.Hc.brick k.val) S := by
    have path := conn ⟨j,hj⟩ k
    induction path with
    | refl => exact connectivityOfRegion_aux_brick A W keep mask j hj _ he off
    | @tail b k _ step ih =>
      obtain ⟨m,hm,hm'⟩ := step
      have valid : m ∈ links A.Hc.h \ A.Hc.omitted := ⟨hm.1,by simp [A.subwall.1]⟩
      have path : A.Hc.edge m 0 ∈ A.Hc.path m := ⟨valid,0,A.Hc.positive _ valid,rfl⟩
      exact connectivityOfRegion_aux_brick A W keep mask k.val k.property _
        (Set.mem_iUnion₂.mpr ⟨m,hm',path⟩)
        (Set.disjoint_left.mp ih (Set.mem_iUnion₂.mpr ⟨m,hm,path⟩))
  apply Set.disjoint_left.mpr
  rintro f ⟨_,u,⟨m,hm,hf,hu⟩,hL⟩ hS
  have far (v) (hv : v ∈ sites A.Hc.h \ W) :
      3 ≤ ‖coord m.1 - coord v‖ ∧ 3 ≤ ‖coord m.2 - coord v‖ := by
    have low := area.margin u hL v hv
    obtain ⟨k,hk⟩ := brickIncidences_aux_cover A.Hc.order hm
    have inside : u ∈ brickSites k := by
      rcases hu with rfl|h
      · exact hk.2.1
      exact (show u = m.2 from h).symm ▸ hk.2.2
    have bound (w) (hw : w ∈ brickSites k) : 3 ≤ ‖coord w - coord v‖ := by
      have le := ((brickIncidences A.Hc A.subwall.1).2.2 k).2 u inside w hw
      have t := dist_triangle (coord u) (coord w) (coord v)
      simp only [dist_eq_norm] at t
      linarith
    exact ⟨bound _ hk.2.1,bound _ hk.2.2⟩
  obtain ⟨k,hk,hf'⟩ := Set.mem_iUnion₂.mp ((cover m hm far).1 hf)
  exact Set.disjoint_left.mp (all ⟨k,hk⟩) hf' hS

private theorem connectivityOfRegion_aux_orth (area : connectivityOfRegion_aux_area A W L M)
    (keep : ∀ e : A.R, (A.loc e ∩ W).Nonempty → e ∈ D)
    {S : Set A.E} (mask : connectivityOfRegion_aux_mask A D S)
    (dis : Disjoint (connectivityOfRegion_aux_edges A L) S)
    {u : Point} (hu : u ∈ M) {Q : Set A.E} (hq : Q ∈ A.retained)
    {e : A.R} (he : e.val ∈ Q) (hl : u ∈ A.loc e)
    {z : A.E → ZMod 2} (hz : z ∈ A.T) (sub : support z ⊆ Q)
    (x : A.R → ZMod 2) (hx : x ∈ A.checkV) (localX : ∀ i ∈ support x, u ∈ A.loc i) :
    S.indicator (A.extend x) ⬝ᵥ z = 0 := by
  have loc : A.loc e ⊆ L := fun v hv ↦ area.near u hu v
    ((independenceAcrossAnnulus_aux_sites A e).2 hv) (independenceAcrossAnnulus_aux_size A e v hv u hl)
  have bound : support x ⊆ D := fun i hi ↦ keep i ⟨u,localX i hi,area.sub (loc hl)⟩
  obtain ⟨y,hy,eq⟩ := mask x hx bound
  obtain ⟨b,hb⟩ := (independenceAcrossAnnulus_aux_mem A _).mp hy
  obtain ⟨⟨⟨w,hw⟩,conn⟩,own,_⟩ := bricksInRectangles A.Hc A.subwall.1 L area.core
  let k := b w
  have zero (i) (hi : i ∈ connectivityOfRegion_aux_edges A L) :
      PlaneWall.gradient A.G b i = 0 := by
    let f : A.R := ⟨i,.inl hi.1⟩
    obtain ⟨v,hv,hm⟩ := hi.2
    have hf : f ∈ D := keep f ⟨v,.inl hv,area.sub hm⟩
    exact (hb.1 f hi.1).symm.trans
      ((eq f hf).trans (Set.indicator_of_notMem (Set.disjoint_left.mp dis hi) _))
  have constant : Set.EqOn b (fun _ ↦ k) (connectivityOfRegion_aux_owned A L) := by
    intro v hv
    obtain ⟨s,hs,ho⟩ := Set.mem_iUnion₂.mp hv
    exact independenceAcrossAnnulus_aux_constant _ b (fun i hi _ _ ↦ zero i hi)
      (conn v (own s hs ho) _ hw)
  have readQ {B} (hB : B ∈ A.retained) {f : A.R} (hf : f.val ∈ B) (hL : A.loc f ⊆ L)
      {t} (ht : t ∈ A.T) (hs : support t ⊆ B) :
      A.extend y ⬝ᵥ t = 0 - k * (A.P t (A.H.vertex A.o)) := by
    have h : support (A.charge t) ⊆ connectivityOfRegion_aux_owned A L := by
      intro v hv
      obtain ⟨s,h,ho⟩ := Set.mem_iUnion₂.mp (((apexLocality A f).2 B hB hf).1 t ht hs hv)
      exact Set.mem_iUnion₂.mpr ⟨s,hL h,ho⟩
    rw [hb.2 B hB t ht hs,dotProduct_comm,dot_eq h constant,dotProduct_comm,
      independenceAcrossAnnulus_aux_charge A k t ht]
  have matchQ : Set.EqOn (S.indicator (A.extend x)) (A.extend y) Q := by
    intro i hi
    have mem : i ∈ A.R := .inr ⟨Q,hq,hi⟩
    let f : A.R := ⟨i,mem⟩
    have same : A.loc f = A.loc e := (independenceAcrossAnnulus_aux_part A hq hi).trans
      (independenceAcrossAnnulus_aux_part A hq he).symm
    have h := eq f (keep f ⟨u,same.symm ▸ hl,area.sub (loc hl)⟩)
    exact h.symm.trans (by simp [Central.extend,mem,f])
  rw [dotProduct_comm,dot_eq sub matchQ,dotProduct_comm,readQ hq he loc hz sub]
  rcases area.partner u hu with sparse | ⟨B,hB,⟨t,ht,hs,ne⟩,far⟩
  · rw [sparse Q hq z hz sub,mul_zero,sub_zero]
  obtain ⟨i,hi⟩ := hB.1.2.1
  let f : A.R := ⟨i,.inr ⟨B,hB,hi⟩⟩
  have eqn := readQ hB (f := f) hi (far f hi).1 ht hs
  have vanish : Set.EqOn (A.extend y) 0 B := by
    intro j hj
    have mem : j ∈ A.R := .inr ⟨B,hB,hj⟩
    let g : A.R := ⟨j,mem⟩
    obtain ⟨v,hv⟩ := (independenceAcrossAnnulus_aux_sites A g).1
    have hg : g ∈ D := keep g ⟨v,hv,area.sub ((far g hj).1 hv)⟩
    have no : x g = 0 := by_contra fun h ↦ (far g hj).2 (localX g h)
    have h : A.extend x j = 0 := by simpa [Central.extend,g,mem] using no
    have heq := eq g hg
    change y g = S.indicator (A.extend x) j at heq
    by_cases hj' : j ∈ S <;> simp [hj',h] at heq <;> simpa [Central.extend,mem,g] using heq
  rw [dotProduct_comm,dot_eq hs vanish,dotProduct_zero,eq_comm,sub_eq_zero,eq_comm] at eqn
  rw [(mul_eq_zero.mp eqn).resolve_right ne,zero_mul,sub_zero]

private theorem connectivityOfRegion_aux_part (area : connectivityOfRegion_aux_area A W L M)
    (keep : ∀ e : A.R, (A.loc e ∩ W).Nonempty → e ∈ D)
    {S : Set A.E} (mask : connectivityOfRegion_aux_mask A D S)
    (dis : Disjoint (connectivityOfRegion_aux_edges A L) S)
    {u : Point} (hu : u ∈ M) {Q : Set A.E} (hq : Q ∈ A.retained)
    {e : A.R} (he : e.val ∈ Q) (hl : u ∈ A.loc e) : e.val ∉ S := by
  intro hit
  have same (f : A.R) (hf : f.val ∈ Q) : u ∈ A.loc f := by
    rw [independenceAcrossAnnulus_aux_part A hq hf,← independenceAcrossAnnulus_aux_part A hq he]
    exact hl
  have inc : Q ⊆ A.R := (Set.subset_sUnion_of_mem hq).trans Set.subset_union_right
  have all : Q ⊆ S := by
    have eq : Q ∩ S = Q := by
      apply hq.1.2.2.2 _ Set.inter_subset_left ⟨_,he,hit⟩
      intro t ht
      rw [← Shared.Binary.dual_dual A.T,Shared.Binary.mem_dual]
      intro w hw
      let x := read (ZMod 2) (Subtype.val : A.R → A.E) (Q.indicator w)
      have ext : A.extend x = Q.indicator w := by
        funext i
        by_cases hi : i ∈ A.R
        · exact apexCentralSpaces_aux_ext A _ hi
        simp [Central.extend,hi,show i ∉ Q from mt (@inc i) hi]
      have hx : x ∈ A.checkV := by
        apply ((apexCentralSpaces A).1 x).mpr
        refine ⟨0,?_,?_⟩
        · rw [map_zero,ext]
          exact fun i hi ↦ Set.indicator_of_notMem
            (fun hm ↦ hq.1.1 hm (apexCentralSpaces_aux_sub A hi)) _
        intro z hz
        rw [ext,dot_cut,dotProduct_comm,zero_dotProduct]
        exact Shared.Binary.mem_dual.mp hw _ (hq.1.2.2.1 z hz.1)
      have localX : ∀ i ∈ support x, u ∈ A.loc i := by
        intro i hi
        exact same i (by_contra fun h ↦ hi (Set.indicator_of_notMem h _))
      have orth := connectivityOfRegion_aux_orth area keep mask dis hu hq he hl
        (hq.1.2.2.1 t ht) (Set.support_indicator_subset ..) x hx localX
      rw [ext,dot_cut,dot_cut,Set.indicator_indicator,Set.indicator_indicator,
        show Q ∩ S ∩ Q = Q ∩ S by grind] at orth
      exact orth
    exact fun i hi ↦ (show i ∈ Q ∩ S by rw [eq]; exact hi).2
  have act := hl
  rw [independenceAcrossAnnulus_aux_part A hq he] at act
  obtain ⟨v,hv,⟨z,hz,sub,ne⟩,nv⟩ := act.2.2
  have active : A.charge z v ≠ 0 := by
    rw [Central.charge,Set.indicator_of_mem nv]
    exact ne
  obtain ⟨w,hw,own⟩ := Set.mem_iUnion₂.mp (((apexLocality A e).2 Q hq he).1 z hz sub active)
  have eq := independenceAcrossAnnulus_aux_owns _ hv (apexLocality_aux_transfer A own)
  obtain rfl : u = w := add_left_cancel eq
  let a : A.Vtx → ZMod 2 := Pi.single v 1
  obtain ⟨x,hx⟩ := independenceAcrossAnnulus_aux_solve A a
  let F := {f : A.R | u ∈ A.loc f}
  have hy : F.indicator x ∈ A.checkV := by
    apply independenceAcrossAnnulus_aux_paste A _ a
    intro i
    by_cases hi : i ∈ F
    · exact ⟨x,a,hx,fun j h ↦ Set.indicator_of_mem (show j ∈ F by change u ∈ A.loc j; rw [h]; exact hi) _,Set.eqOn_refl _ _⟩
    refine ⟨0,0,independenceAcrossAnnulus_aux_zero A,?_,?_⟩
    · intro j h
      apply Set.indicator_of_notMem
      change u ∉ A.loc j
      rw [h]
      exact hi
    intro t ht
    obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp ht
    have diff : t ≠ v := by
      rintro rfl
      exact hi (show u ∈ A.loc i from (independenceAcrossAnnulus_aux_owns _ own hw').symm ▸ hw)
    exact Pi.single_eq_of_ne diff _
  have orth := connectivityOfRegion_aux_orth area keep mask dis hu hq he hl hz sub
    _ hy (fun i h ↦ show i ∈ F from Set.support_indicator_subset h)
  have sameQ : Set.EqOn (S.indicator (A.extend (F.indicator x))) (A.extend x) Q := by
    intro i hi
    rw [Set.indicator_of_mem (all hi)]
    have h : (⟨i,inc hi⟩ : A.R) ∈ F := same _ hi
    simp [Central.extend,inc hi,h]
  rw [dotProduct_comm,dot_eq sub sameQ,dotProduct_comm,hx.2 Q hq z hz sub] at orth
  exact active (by simpa [a] using orth)

private theorem connectivityOfRegion_aux_route (area : connectivityOfRegion_aux_area A W L M)
    (keep : ∀ e : A.R, (A.loc e ∩ W).Nonempty → e ∈ D)
    (V : BinarySpace A.R) (pol : V = A.checkV ∨ V = dual A.checkV) :
    ∃ C, ProjectionComponent V D C ∧ ∀ e : A.R, (A.loc e ∩ M).Nonempty → e ∈ C := by
  obtain ⟨i,hi⟩ := connectivityOfRegion_aux_chain area keep
  obtain ⟨tag,_,comp⟩ := Shared.Clique.splitComponents (proj V D)
  let T := tag ⁻¹' {tag i}
  let C := (Subtype.val : D → A.R) '' T
  let S := (Subtype.val : A.R → A.E) '' Cᶜ
  have mem (e : A.R) : e.val ∈ S ↔ e ∉ C := by
    change e ∈ (Subtype.val : A.R → A.E) ⁻¹' S ↔ _
    rw [show (Subtype.val : A.R → A.E) ⁻¹' S = Cᶜ from
      Set.preimage_image_eq _ Subtype.val_injective]
    rfl
  have eq : (Subtype.val : D → A.R) ⁻¹' C = T := Set.preimage_image_eq _ Subtype.val_injective
  have hc : Component (proj V D) T := comp i
  have split : Splits (proj V D) {e : D | e.val.val ∈ S} := by
    have he : {e : D | e.val.val ∈ S} = Tᶜ := by
      ext e
      rw [Set.mem_ofPred_eq,mem,← Set.mem_preimage,eq]
      rfl
    rw [he,Splits,conn_eq,Shared.Binary.cutOrder_compl,← conn_eq]
    exact (exposedLinearForms_aux_split _ T).mpr hc.2.1
  have mask := connectivityOfRegion_aux_move V pol S split
  have dis := hi S mask (fun h ↦ (mem i.val).mp h ⟨i,rfl,rfl⟩)
  refine ⟨C,⟨?_,by rw [eq]; exact hc⟩,?_⟩
  · rintro _ ⟨f,_,rfl⟩
    exact f.property
  rintro e ⟨u,hl,hu⟩
  by_contra off
  have he := (mem e).mpr off
  rcases e.property with wall|⟨Q,hq,he'⟩
  · have hm : u ∈ L := area.near u hu u ((independenceAcrossAnnulus_aux_sites A e).2 hl) (by simp)
    have hw : u ∈ A.Hc.location e.val := by
      rcases hl with h|⟨_,Q,hq,he',_⟩
      · exact h
      exact (hq.1.1 he' (apexCentralSpaces_aux_sub A wall)).elim
    exact Set.disjoint_left.mp dis ⟨wall,u,hw,hm⟩ he
  exact connectivityOfRegion_aux_part area keep mask dis hu hq he' hl he

private theorem connectivityOfRegion_aux_pick (A : Central p b α) (L : Set Point)
    (c : ℝ × ℝ) (d : ℝ) (lo : 2*(α : ℝ) < d)
    (fit : ∀ w : ℝ × ℝ, ‖w-c‖ = d →
      (2 ≤ w.1 ∧ w.1 + α ≤ 2*(A.Hc.h : ℝ)-1 ∧ 2 ≤ w.2 ∧ w.2 + α ≤ (A.Hc.h : ℝ)-1) ∧
      ∀ v ∈ sites A.Hc.h, ‖coord v - w‖ ≤ 2*(α : ℝ) → v ∈ L ∧ v ∈ box A.Hc.h (1/2))
    (u : Point) : connectivityOfRegion_aux_partner A L u := by
  have hd : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) α]
  have select : ∃ w : ℝ × ℝ, ‖w-c‖ = d ∧ d ≤ ‖coord u - w‖ := by
    rcases le_total (coord u).1 c.1 with h|h
    · refine ⟨(c.1+d,c.2),?_,?_⟩
      · simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hd,max_eq_left hd]
      rw [Prod.norm_def]
      apply le_max_of_le_left
      simp only [Prod.fst_sub,Real.norm_eq_abs]
      exact (show d ≤ -((coord u).1 - (c.1+d)) by linarith).trans (neg_le_abs _)
    refine ⟨(c.1-d,c.2),?_,?_⟩
    · simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hd,max_eq_left hd]
    rw [Prod.norm_def]
    apply le_max_of_le_left
    simp only [Prod.fst_sub,Real.norm_eq_abs]
    exact (show d ≤ (coord u).1 - (c.1-d) by linarith).trans (le_abs_self _)
  obtain ⟨w,hw,hu⟩ := select
  obtain ⟨small,mid⟩ := fit w hw
  rcases independenceAcrossAnnulus_aux_dichotomy A w small
      (fun v hv le ↦ (mid v hv (le.trans (by linarith [Nat.cast_nonneg (α := ℝ) α]))).2)
      with sparse|⟨Q,hq,odd,v,hv,le,act⟩
  · exact .inl sparse
  refine .inr ⟨Q,hq,odd,fun e he ↦ ?_⟩
  have h : v ∈ A.loc e := .inr ⟨hv,Q,hq,he,act⟩
  have near (s) (hs : s ∈ A.loc e) : ‖coord s - w‖ ≤ 2*(α : ℝ) := by
    have t := dist_triangle (coord s) (coord v) w
    simp only [dist_eq_norm] at t
    linarith only [t,le,independenceAcrossAnnulus_aux_size A e s hs v h]
  exact ⟨fun s hs ↦ (mid s ((independenceAcrossAnnulus_aux_sites A e).2 hs) (near s hs)).1,
    fun h ↦ lo.not_ge (hu.trans (near u h))⟩

private theorem connectivityOfRegion_aux_global (A : Central p b α)
    (large : 100*(α+1) ≤ A.Hc.h) :
    connectivityOfRegion_aux_area A (sites A.Hc.h) (sites A.Hc.h) (sites A.Hc.h) := by
  have full : Rectangular A.Hc.h (sites A.Hc.h) := by
    refine ⟨⟨(1,1),(2*A.Hc.h,A.Hc.h),⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,?_,?_⟩,?_⟩
    · dsimp; omega
    · dsimp; omega
    left
    symm
    apply Set.inter_eq_left.mpr
    exact fun u h ↦ ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2.1⟩
  refine ⟨full,full,Set.Subset.rfl,fun _ _ _ h ↦ (h.2 h.1).elim,fun _ _ _ h _ ↦ h,?_⟩
  intro u _
  have ha : (1:ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
  have high : 100*((α:ℝ)+1) ≤ A.Hc.h := by exact_mod_cast large
  apply connectivityOfRegion_aux_pick A _ (center A.Hc.h) (10*α) (by linarith) _ u
  intro w hw
  constructor
  · have h := le_of_eq hw
    simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,center,abs_le] at h
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,high,h]
  intro v hv le
  have t := dist_triangle (coord v) w (center A.Hc.h)
  simp only [dist_eq_norm,hw] at t
  rw [Prod.norm_def,max_le_iff] at t
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at t
  exact ⟨hv,hv,by linarith [t.1],by linarith [t.2]⟩

private theorem connectivityOfRegion_aux_points (U : Region) (h : ℕ) (u : Point) :
    u ∈ U.points h ↔ u ∈ sites h ∧ ‖coord u - U.c‖ ≤ U.outer ∧
      ∀ r, U.inner = some r → r < ‖coord u - U.c‖ := by
  constructor
  · rintro ⟨⟨hu,le⟩,off⟩
    refine ⟨hu,le,fun r hr ↦ lt_of_not_ge fun h ↦ off ?_⟩
    rw [hr]
    exact ⟨hu,h⟩
  rintro ⟨hu,le,hr⟩
  refine ⟨⟨hu,le⟩,?_⟩
  cases he : U.inner with
  | none => exact Set.notMem_empty _
  | some r => exact fun h ↦ (hr r he).not_ge (show u ∈ ballSites _ U.c r from h).2

private theorem connectivityOfRegion_aux_local (A : Central p b α) (U : Region)
    (adm : Admissible A U) :
    ∃ L, connectivityOfRegion_aux_area A (U.points A.Hc.h) L (U.middle.points A.Hc.h) := by
  have ha : (1:ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
  let r : ℝ := U.inner.getD 0
  have gap : 0 ≤ r ∧ 300*(α:ℝ) ≤ U.outer-r ∧ ∀ s, U.inner = some s → 100*(α:ℝ) ≤ s ∧ r = s := by
    have size := adm.1
    unfold r
    cases h : U.inner with
    | none =>
      rw [h] at size
      change 3*(100*(α:ℝ)) ≤ U.outer at size
      simp
      linarith
    | some s =>
      rw [h] at size
      change 100*(α:ℝ) ≤ s ∧ 3*(100*(α:ℝ)) ≤ U.outer-s at size
      simp
      constructor
      · linarith
      exact ⟨by linarith,size.1⟩
  have bound := independenceAcrossAnnulus_aux_bounds A U adm (by linarith [gap.1,gap.2.1])
  let K : Region := ⟨U.c,U.inner.map (· + 6),U.outer - 6⟩
  have shape : Rectangular A.Hc.h (K.points A.Hc.h) := by
    apply independenceAcrossAnnulus_aux_frame
    · change 4 ≤ U.outer - 6
      linarith [gap.1,gap.2.1]
    · intro s h
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      change 4 ≤ t+6 ∧ 10 ≤ U.outer-6-(t+6)
      constructor <;> linarith [gap.2.1,gap.2.2 t ht]
    dsimp only [K]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  have middle (u) (hu : u ∈ U.middle.points A.Hc.h) :
      ‖coord u - U.c‖ ≤ U.outer - 100*α ∧
      ∀ t, U.inner = some t → t + 100*α < ‖coord u - U.c‖ := by
    obtain ⟨_,hi,lo⟩ := (connectivityOfRegion_aux_points _ _ _).mp hu
    cases h : U.inner with
    | none =>
      simp only [Region.middle,h] at hi
      have eq : r = 0 := by simp [r,h]
      exact ⟨by linarith [gap.2.1],by simp⟩
    | some t =>
      have he := (gap.2.2 _ h).2
      simp only [Region.middle,h] at hi lo
      refine ⟨by linarith [gap.2.1],fun s hs ↦ ?_⟩
      obtain rfl := Option.some.inj hs
      have l := lo (t+(U.outer-t)/3) rfl
      linarith [gap.2.1]
  refine ⟨K.points A.Hc.h,independenceAcrossAnnulus_aux_shape A U adm,shape,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨h,hi,lo⟩ := (connectivityOfRegion_aux_points _ _ _).mp hv
    change ‖coord v - U.c‖ ≤ U.outer - 6 at hi
    refine (connectivityOfRegion_aux_points _ _ _).mpr ⟨h,by linarith,fun s hs ↦ ?_⟩
    have le : s+6 < ‖coord v - U.c‖ := lo (s+6) (by simp [K,hs])
    linarith
  · intro u hu v hv
    obtain ⟨_,hi,lo⟩ := (connectivityOfRegion_aux_points _ _ _).mp hu
    change ‖coord u - U.c‖ ≤ U.outer-6 at hi
    by_contra! near
    have l := dist_triangle (coord u) (coord v) U.c
    have h := dist_triangle (coord v) (coord u) U.c
    rw [dist_comm (coord v) (coord u)] at h
    simp only [dist_eq_norm] at l h
    apply hv.2
    refine (connectivityOfRegion_aux_points _ _ _).mpr ⟨hv.1,by linarith,fun s hs ↦ ?_⟩
    have le : s+6 < ‖coord u - U.c‖ := lo (s+6) (by simp [K,hs])
    linarith
  · intro u hu v hv small
    obtain ⟨hi,lo⟩ := middle u hu
    have l := dist_triangle (coord u) (coord v) U.c
    have h := dist_triangle (coord v) (coord u) U.c
    rw [dist_comm (coord u) (coord v)] at l
    simp only [dist_eq_norm] at l h
    apply (connectivityOfRegion_aux_points _ _ _).mpr
    refine ⟨hv,?_,fun s hs ↦ ?_⟩
    · change ‖coord v - U.c‖ ≤ U.outer-6
      linarith
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
    change t+6 < ‖coord v - U.c‖
    linarith [lo t ht]
  intro u _
  let d := (r+U.outer)/2
  have pad : r+150*α ≤ d ∧ d ≤ U.outer-150*α := by
    unfold d
    constructor <;> linarith [gap.2.1]
  apply connectivityOfRegion_aux_pick A _ U.c d (by linarith [gap.1,pad.1]) _ u
  intro w hw
  constructor
  · have close := le_of_eq hw
    simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,abs_le] at close
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [bound,close,ha,pad.2]
  intro v hv small
  have l := dist_triangle w (coord v) U.c
  have h := dist_triangle (coord v) w U.c
  rw [dist_comm w (coord v)] at l
  simp only [dist_eq_norm,hw] at l h
  have hi : ‖coord v - U.c‖ ≤ U.outer-6 := by linarith [pad.2]
  constructor
  · refine (connectivityOfRegion_aux_points _ _ _).mpr ⟨hv,hi,fun s hs ↦ ?_⟩
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
    change t+6 < ‖coord v - U.c‖
    linarith [pad.1,(gap.2.2 _ ht).2]
  have hh := adm.2 (coord v) (by unfold scale; linarith)
  have ord : (2:ℝ) ≤ A.Hc.h := by exact_mod_cast A.Hc.order
  exact ⟨hv,by linarith [hh.1],by linarith [hh.2]⟩

end

/-- Theorem 8.14, Claim 3 (Connectivity of a region). Under the standing
assumptions through Step 5, the elements touching the middle belong to one
component of either projected space whenever all elements meeting the region
are kept. The whole central space is connected for sufficiently large central wall orders. -/
theorem connectivityOfRegion (p b α : ℕ) :
    (∀ (A : Central p b α) (U : Region), Admissible A U →
      ∀ E' : Set A.R, touching A U ⊆ E' → ∀ V : BinarySpace A.R, V = A.checkV ∨ V = dual A.checkV →
        ∃ C, ProjectionComponent V E' C ∧ touching A U.middle ⊆ C) ∧
    ∀ᶠ h in Filter.atTop, ∀ A : Central p b α, A.Hc.h = h → PlaneWall.ConnectedSpace A.checkV := by
  constructor
  · intro A U adm D keep V pol
    obtain ⟨L,area⟩ := connectivityOfRegion_aux_local A U adm
    exact connectivityOfRegion_aux_route area (D := D) (fun _ h ↦ keep h) V pol
  filter_upwards [Filter.eventually_ge_atTop (100*(α+1))] with h large
  intro A he
  subst h
  obtain ⟨C,hc,all⟩ := connectivityOfRegion_aux_route (connectivityOfRegion_aux_global A large)
    (D := Set.univ) (fun _ _ ↦ trivial) A.checkV (.inl rfl)
  have full : C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro e
    obtain ⟨⟨u,hu⟩,sub⟩ := independenceAcrossAnnulus_aux_sites A e
    exact all e ⟨u,hu,sub hu⟩
  subst C
  obtain ⟨i,_⟩ := hc.2.1
  refine ⟨⟨i.val,trivial⟩,fun x hx ↦ by simpa using hx,?_⟩
  rintro T ht ⟨e,he⟩ h
  have split := ((splitsAndComponents A.checkV).1 T
    ((exposedLinearForms_aux_split _ _).mpr h)).2 Set.univ |>.1
  have sub := independenceAcrossAnnulus_aux_comp _ hc.2
    ((exposedLinearForms_aux_split _ _).mp split) ⟨⟨e,trivial⟩,trivial,he⟩
  exact Set.eq_univ_of_forall fun j ↦ @sub ⟨j,trivial⟩ trivial

end GroupOptimization.DeltaModularIP
end

import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexCentralSpaces
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexLocality
import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.QuotientRank

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Binary (restrictCoords mem_sectionSpace)
open Shared.QuotientDevice (block_iff)
open Shared.Clique.Pasting (dot_eq dot_cut)

variable {p b α : ℕ} {A : Central p b α}

theorem independenceAcrossAnnulus_aux_sites (A : Central p b α) (e : A.R) :
    (A.loc e).Nonempty ∧ A.loc e ⊆ sites A.Hc.h := by
  constructor
  · rcases e.property with he | ⟨Q,hq,he⟩
    · obtain ⟨l,hl,hm⟩ := Set.mem_iUnion₂.mp he
      exact ⟨l.1,.inl ⟨l,hl,hm,by simp⟩⟩
    obtain ⟨u,hu,hact⟩ := hq.2
    obtain ⟨v,hv,hr,_⟩ := hact.2
    refine ⟨u,.inr ⟨hu.1,Q,hq,he,hact.1,v,hv,hr,?_⟩⟩
    intro h
    change v = A.H.vertex A.o at h
    rcases hv.2 with eq | ⟨l,hl,_,i,hi,hi',heq⟩
    · exact A.groundOutside (.inl ⟨u,hu.1,
        (A.subwall.2.2.2.2.2.1 u hu.1).trans (eq.symm.trans h)⟩)
    exact A.H.fresh l hl i hi hi' ⟨_,A.nearCorner.1,(heq.trans h).symm⟩
  rintro u (⟨l,hl,_,h⟩|h)
  · rcases h with rfl | h
    · exact hl.1
    exact (show u = l.2 from h).symm ▸ hl.2.1
  exact h.1

theorem independenceAcrossAnnulus_aux_comp {E : Type} (V : BinarySpace E) {S T : Set E}
    (hc : Component V S) (ht : ∀ x ∈ V, T.indicator x ∈ V)
    (h : (S ∩ T).Nonempty) : S ⊆ T := by
  have eq := hc.2.2 (S ∩ T) Set.inter_subset_left h (fun x hx ↦ by
    rw [← Set.indicator_indicator]
    exact hc.2.1 _ (ht x hx))
  exact fun e he ↦ (show e ∈ S ∩ T from eq.symm ▸ he).2

theorem independenceAcrossAnnulus_aux_link (A : Central p b α) {l : Point × Point}
    {e : A.R} (he : e.val ∈ A.Hc.path l) :
    A.loc e = {l.1,l.2} := by
  ext u
  constructor
  · rintro (⟨m,hm,hf,h⟩|⟨_,Q,hq,hf,_⟩)
    · obtain ⟨hl,i,hi,ei⟩ := he
      obtain ⟨hm',j,hj,ej⟩ := hf
      have eq := A.Hc.privateEdges (x₁ := (m,j)) (x₂ := (l,i))
        ⟨hm',hj⟩ ⟨hl,hi⟩ (ej.trans ei.symm)
      have same : m = l := congrArg Prod.fst eq
      exact same ▸ h
    exact False.elim (hq.1.1 hf (apexCentralSpaces_aux_sub A
      (Set.mem_iUnion₂.mpr ⟨l,he.1.1,he⟩)))
  exact fun h ↦ .inl ⟨l,he.1.1,he,h⟩

theorem independenceAcrossAnnulus_aux_part (A : Central p b α) {Q : Set A.E} (hq : Q ∈ A.retained)
    {e : A.R} (he : e.val ∈ Q) :
    A.loc e = {u ∈ sites A.Hc.h | A.d + u ∈ active A.H A.T A.P Q {A.H.vertex A.o}} := by
  ext u
  constructor
  · rintro (⟨m,hm,hf,_⟩|⟨hu,Q',hQ',he',ha⟩)
    · exact False.elim (hq.1.1 he (apexCentralSpaces_aux_sub A
        (Set.mem_iUnion₂.mpr ⟨m,hm,hf⟩)))
    have eq : Q' = Q := Set.Subset.antisymm
      (independenceAcrossAnnulus_aux_comp _ hQ'.1.2 hq.1.2.2.1 ⟨_,he',he⟩)
      (independenceAcrossAnnulus_aux_comp _ hq.1.2 hQ'.1.2.2.1 ⟨_,he,he'⟩)
    exact ⟨hu,eq ▸ ha⟩
  exact fun h ↦ .inr ⟨h.1,Q,hq,he,h.2⟩

theorem independenceAcrossAnnulus_aux_size (A : Central p b α) (e : A.R) :
    ∀ u ∈ A.loc e, ∀ v ∈ A.loc e, ‖coord u - coord v‖ ≤ (α : ℝ) := by
  rcases e.property with he | ⟨Q,hq,he⟩
  · obtain ⟨l,hl,hm⟩ := Set.mem_iUnion₂.mp he
    rw [independenceAcrossAnnulus_aux_link A hm]
    have le : (1 : ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
    have length : ‖coord l.1 - coord l.2‖ ≤ 1 := by
      rcases hl.2.2 with h|⟨h,_⟩ <;>
        simp [h,coord,Prod.norm_def]
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    exact ⟨⟨by simp,(length.trans le)⟩,⟨by rw [norm_sub_rev]; exact length.trans le,by simp⟩⟩
  rw [independenceAcrossAnnulus_aux_part A hq he]
  intro u hu v hv
  have hs := (A.margin u ⟨⟨hu.1.1,hu.1.2.2.1⟩,hu.1.2.1,hu.1.2.2.2.1⟩).1
  obtain ⟨w,hw,hread⟩ := hu.2.2
  have ha : A.d + u ∈ active A.H A.T A.P Q ∅ :=
    ⟨hu.2.1,w,hw,hread.1,Set.notMem_empty _⟩
  have le := A.diameter Q hq.1 ⟨_,ha,hs⟩ _ hu.2 _ hv.2
  have eq (x : Point) : coord (A.d + x) = coord A.d + coord x := by simp [coord]
  rwa [eq,eq,add_sub_add_left_eq_sub] at le

theorem independenceAcrossAnnulus_aux_constant {W E : Type} (G : PlaneWall.Graph W E)
    (a : W → ZMod 2) {S : Set E} {D : Set W}
    (h : ∀ e ∈ S, G e false ∈ D → G e true ∈ D → PlaneWall.gradient G a e = 0)
    {u v : W} (path : Joined G S D u v) : a u = a v := by
  obtain ⟨_,_,walk⟩ := path
  induction walk with
  | refl => rfl
  | tail _ r ih =>
    obtain ⟨hu,hv,e,he,b,rfl,rfl⟩ := r
    apply (ih hu).trans
    cases b
    · exact (sub_eq_zero.mp (h e he hu hv)).symm
    exact sub_eq_zero.mp (h e he hv hu)

theorem independenceAcrossAnnulus_aux_closed {E : Type} (V : BinarySpace E)
    {S Y : Set E} (sub : Y ⊆ S) :
    (∀ y ∈ sect V S, (Subtype.val ⁻¹' Y : Set S).indicator y ∈ sect V S) ↔
      ∀ x, S.indicator x ∈ V → Y.indicator x ∈ V := by
  have step (x : E → ZMod 2) :
      (Subtype.val ⁻¹' Y : Set S).indicator (restrictCoords (ZMod 2) S x) ∈ sect V S ↔
      Y.indicator x ∈ V := by
    have eq : (Subtype.val ⁻¹' Y : Set S).indicator (restrictCoords (ZMod 2) S x) =
        restrictCoords (ZMod 2) S (Y.indicator x) := by
      funext i
      by_cases hi : i.val ∈ Y <;> simp [hi]
    rw [eq]
    exact (block_iff V S _).trans (by rw [Set.indicator_indicator,Set.inter_eq_right.mpr sub])
  constructor
  · exact fun h x hx ↦ (step x).mp (h _ ((block_iff V S x).mpr hx))
  intro h y hy
  obtain ⟨x,hx,hz,rfl⟩ := mem_sectionSpace.mp hy
  exact (step x).mpr (h x ((block_iff V S x).mp (mem_sectionSpace.mpr ⟨x,hx,hz,rfl⟩)))

theorem independenceAcrossAnnulus_aux_owns {W E : Type} {G : PlaneWall.Graph W E}
    (H : Wall G) {u w : Point} {v : W} (hu : v ∈ H.owns u) (hw : v ∈ H.owns w) : u = w := by
  obtain ⟨hs,h⟩ := hu
  obtain ⟨ht,k⟩ := hw
  rcases h with rfl|⟨l,hl,rfl,i,hi,hi',rfl⟩ <;>
    rcases k with h|⟨m,hm,rfl,j,hj,hj',he⟩
  · exact H.distinct hs ht h
  · exact (H.fresh m hm j hj hj' ⟨u,hs,he.symm⟩).elim
  · exact (H.fresh l hl i hi hi' ⟨w,ht,h.symm⟩).elim
  have eq := H.privateVertices (x₁ := (m,j)) (x₂ := (l,i)) ⟨hm,hj,hj'⟩ ⟨hl,hi,hi'⟩ he
  cases eq
  rfl

def independenceAcrossAnnulus_aux_reads (A : Central p b α)
    (x : A.R → ZMod 2) (a : A.Vtx → ZMod 2) : Prop :=
  (∀ e : A.R, e.val ∈ A.Hc.edges → x e = PlaneWall.gradient A.G a e.val) ∧
  ∀ Q ∈ A.retained, ∀ z ∈ A.T, support z ⊆ Q → A.extend x ⬝ᵥ z = a ⬝ᵥ A.charge z

theorem independenceAcrossAnnulus_aux_mem (A : Central p b α) (x : A.R → ZMod 2) :
    x ∈ A.checkV ↔ ∃ a, independenceAcrossAnnulus_aux_reads A x a := by
  rw [(apexCentralSpaces A).1]
  constructor
  · rintro ⟨a,hg,ht⟩
    refine ⟨a,fun e he ↦ ?_,fun Q hQ z hz hs ↦ ht z
      ⟨hz,hs.trans (Set.subset_sUnion_of_mem hQ)⟩⟩
    simpa [Central.extend,e.property] using hg he
  rintro ⟨a,hg,ht⟩
  refine ⟨a,fun i hi ↦ ?_,fun z hz ↦ ?_⟩
  · have h : i ∈ A.R := .inl hi
    exact (show A.extend x i = x ⟨i,h⟩ by simp [Central.extend,h]).trans (hg _ hi)
  have aux (B : Set (Set A.E)) (hb : B ⊆ A.retained) (u : A.E → ZMod 2)
      (hu : u ∈ A.T) (hs : support u ⊆ ⋃₀ B) : A.extend x ⬝ᵥ u = a ⬝ᵥ A.charge u := by
    induction B, B.toFinite using Set.Finite.induction_on generalizing u with
    | empty =>
      have eq : u = 0 := funext fun i ↦ by_contra fun h ↦ by simpa using hs (show i ∈ support u from h)
      simp [eq,Central.charge]
    | @insert Q B _ _ ih =>
      have hq := hb (Set.mem_insert Q B)
      have h := hq.1.2.2.1 u hu
      have he := ht Q hq _ h (Set.support_indicator_subset ..)
      have sub : support (u - Q.indicator u) ⊆ ⋃₀ B := by
        intro i hi
        by_cases hm : i ∈ Q
        · exact (hi (by simp [hm])).elim
        rw [Set.sUnion_insert] at hs
        exact (hs (show i ∈ support u from fun eq ↦ hi (by simp [hm,eq]))).resolve_left hm
      have rec' := ih ((Set.subset_insert _ _).trans hb) _ (A.T.sub_mem hu h) sub
      let L := (Shared.Relations.Splitting.restrict {A.H.vertex A.o}ᶜ).comp A.P
      change A.extend x ⬝ᵥ (u - Q.indicator u) = a ⬝ᵥ L (u - Q.indicator u) at rec'
      rw [dotProduct_sub,map_sub,dotProduct_sub,he] at rec'
      exact sub_left_inj.mp rec'
  exact aux _ Set.Subset.rfl z hz.1 hz.2

theorem independenceAcrossAnnulus_aux_solve (A : Central p b α) (a : A.Vtx → ZMod 2) :
    ∃ x, independenceAcrossAnnulus_aux_reads A x a := by
  obtain ⟨f,hf⟩ := apexLocality_aux_transpose A.P
  let g := f (({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator a)
  let w := A.Hc.edges.piecewise (PlaneWall.gradient A.G a) g
  refine ⟨read (ZMod 2) (Subtype.val : A.R → A.E) w,
    fun e he ↦ Set.piecewise_eq_of_mem _ _ _ he,?_⟩
  intro Q hQ z _ sub
  have same : Set.EqOn w g Q := fun i hi ↦
    Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ hQ.1.1 hi (apexCentralSpaces_aux_sub A h))
  have inc : Q ⊆ A.R := (Set.subset_sUnion_of_mem hQ).trans Set.subset_union_right
  rw [dotProduct_comm,dot_eq sub (((apexCentralSpaces_aux_ext A w).mono inc).trans same),
    dotProduct_comm]
  exact (hf _ z).trans (dot_cut _ _ _)

theorem independenceAcrossAnnulus_aux_paste (A : Central p b α)
    (y : A.R → ZMod 2) (a : A.Vtx → ZMod 2)
    (localEq : ∀ e : A.R, ∃ x b, independenceAcrossAnnulus_aux_reads A x b ∧
      (∀ f : A.R, A.loc f = A.loc e → y f = x f) ∧
      Set.EqOn a b (⋃ u ∈ A.loc e, A.Hc.owns u)) : y ∈ A.checkV := by
  apply (independenceAcrossAnnulus_aux_mem A y).mpr
  refine ⟨a,?_,?_⟩
  · intro e he
    obtain ⟨x,b,hx,hf,hb⟩ := localEq e
    have sub := ((apexLocality A e).1 he).1
    rw [hf e rfl,hx.1 e he]
    exact congrArg₂ (· - ·) (hb (sub ⟨true,rfl⟩)).symm (hb (sub ⟨false,rfl⟩)).symm
  intro Q hQ z hz sub
  obtain ⟨i,hi⟩ := hQ.1.2.1
  have incl : Q ⊆ A.R := (Set.subset_sUnion_of_mem hQ).trans Set.subset_union_right
  let e : A.R := ⟨i,incl hi⟩
  obtain ⟨x,b,hx,hf,hb⟩ := localEq e
  have eq : Set.EqOn (A.extend y) (A.extend x) Q := by
    intro j hj
    let f : A.R := ⟨j,incl hj⟩
    have same : A.loc f = A.loc e := (independenceAcrossAnnulus_aux_part A hQ hj).trans
      (independenceAcrossAnnulus_aux_part A hQ hi).symm
    simpa [Central.extend,incl hj,f] using hf f same
  have hs := ((apexLocality A e).2 Q hQ hi).1 z hz sub
  rw [dotProduct_comm,dot_eq sub eq,dotProduct_comm,hx.2 Q hQ z hz sub,
    dotProduct_comm a,dot_eq hs hb,dotProduct_comm]

theorem independenceAcrossAnnulus_aux_zero (A : Central p b α) :
    independenceAcrossAnnulus_aux_reads A 0 0 := by
  constructor
  · simp
  intro Q hQ z hz hs
  have eq : A.extend 0 = 0 := by
    funext i
    by_cases h : i ∈ A.R <;> simp [Central.extend,h]
  simp [eq]

theorem independenceAcrossAnnulus_aux_bounds (A : Central p b α) (U : Region)
    (adm : Admissible A U) (pos : 0 ≤ U.outer) :
    2 ≤ U.c.1 - U.outer ∧ U.c.1 + U.outer ≤ 2*(A.Hc.h : ℝ)-1 ∧
    2 ≤ U.c.2 - U.outer ∧ U.c.2 + U.outer ≤ (A.Hc.h : ℝ)-1 := by
  let t := U.outer + scale α
  have ha : (1 : ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
  have ht : 0 ≤ t := by unfold t scale; positivity
  have l := adm.2 (U.c.1-t,U.c.2-t) (by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht]; exact le_rfl)
  have r := adm.2 (U.c.1+t,U.c.2+t) (by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht]; exact le_rfl)
  simp only [center,abs_le,t,scale] at l r
  have ho : (2 : ℝ) ≤ A.Hc.h := by exact_mod_cast A.Hc.order
  constructor
  · linarith only [l.1.1,ho,ha]
  refine ⟨?_,?_,?_⟩ <;> linarith only [l.2.1,r.1.2,r.2.2,ho,ha]

private theorem independenceAcrossAnnulus_aux_rect (h : ℕ) (c : ℝ × ℝ) (r : ℝ) (low : 4 ≤ r)
    (bound : 1 ≤ c.1 - r ∧ c.1 + r ≤ 2*(h : ℝ) ∧ 1 ≤ c.2 - r ∧ c.2 + r ≤ (h : ℝ)) :
    ∃ B : Rectangle h, B.lo = (⌈c.1-r⌉₊,⌈c.2-r⌉₊) ∧ B.hi = (⌊c.1+r⌋₊,⌊c.2+r⌋₊) ∧
      ∀ u : Point, u ∈ Set.Icc B.lo B.hi ↔ ‖coord u - c‖ ≤ r := by
  have side (a : ℝ) (b : ℕ) (l : 1 ≤ a-r) (u : a+r ≤ b) :
      1 ≤ ⌈a-r⌉₊ ∧ ⌊a+r⌋₊ ≤ b ∧ ⌈a-r⌉₊+3 ≤ ⌊a+r⌋₊ := by
    have lo : (1:ℝ) ≤ (⌈a-r⌉₊ : ℝ) := l.trans (Nat.le_ceil _)
    refine ⟨by exact_mod_cast lo,Nat.floor_le_of_le u,Nat.le_floor ?_⟩
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a-r)]
  obtain ⟨x,x',xx⟩ := side c.1 (2*h) bound.1 (by push_cast; exact bound.2.1)
  obtain ⟨y,y',yy⟩ := side c.2 h bound.2.2.1 bound.2.2.2
  refine ⟨⟨(⌈c.1-r⌉₊,⌈c.2-r⌉₊),(⌊c.1+r⌋₊,⌊c.2+r⌋₊),⟨x,y⟩,⟨x',y'⟩,xx,yy⟩,rfl,rfl,fun u ↦ ?_⟩
  simp only [Set.mem_Icc,Prod.le_def,Nat.ceil_le,Nat.le_floor_iff (by linarith [bound.1] : 0 ≤ c.1+r),
    Nat.le_floor_iff (by linarith [bound.2.2.1] : 0 ≤ c.2+r),coord,Prod.norm_def,Prod.fst_sub,
    Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le]
  constructor <;> intro h' <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem independenceAcrossAnnulus_aux_frame (A : Central p b α) (U : Region)
    (lo : 4 ≤ U.outer) (inner : ∀ r, U.inner = some r → 4 ≤ r ∧ 10 ≤ U.outer - r)
    (bound : 2 ≤ U.c.1 - U.outer ∧ U.c.1 + U.outer ≤ 2*(A.Hc.h : ℝ)-1 ∧
      2 ≤ U.c.2 - U.outer ∧ U.c.2 + U.outer ≤ (A.Hc.h : ℝ)-1) :
    Rectangular A.Hc.h (U.points A.Hc.h) := by
  obtain ⟨B,bl,bh,hB⟩ := independenceAcrossAnnulus_aux_rect A.Hc.h U.c U.outer lo
    (by refine ⟨?_,?_,?_,?_⟩ <;> linarith)
  refine ⟨B,?_⟩
  cases he : U.inner with
  | none =>
    left
    ext u
    simp [Region.points,he,ballSites,hB]
  | some r =>
    have h := inner r he
    obtain ⟨D,dl,dh,hD⟩ := independenceAcrossAnnulus_aux_rect A.Hc.h U.c r (by linarith)
      (by refine ⟨?_,?_,?_,?_⟩ <;> linarith)
    have gap (a : ℝ) (l : 2 ≤ a-U.outer) :
        ⌈a-U.outer⌉₊ + 4 ≤ ⌈a-r⌉₊ ∧ ⌊a+r⌋₊ + 4 ≤ ⌊a+U.outer⌋₊ := by
      constructor
      · have goal : (⌈a-U.outer⌉₊ : ℝ) + 4 ≤ ⌈a-r⌉₊ := by
          linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a-U.outer),Nat.le_ceil (a-r)]
        exact_mod_cast goal
      apply Nat.le_floor
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ a+r)]
    have x := gap U.c.1 bound.1
    have y := gap U.c.2 bound.2.2.1
    refine .inr ⟨D,?_,?_,?_⟩
    · rw [bl,dl]; exact ⟨x.1,y.1⟩
    · rw [bh,dh]; exact ⟨x.2,y.2⟩
    ext u
    simp only [Region.points,he,Option.elim_some,ballSites,Set.mem_sdiff,Set.mem_inter_iff,
      Set.mem_ofPred_eq,hB,hD]
    tauto

theorem independenceAcrossAnnulus_aux_shape (A : Central p b α) (U : Region)
    (adm : Admissible A U) : Rectangular A.Hc.h (U.points A.Hc.h) := by
  have ha : (1 : ℝ) ≤ α := by exact_mod_cast A.parameters.2.2
  have hs : 100 ≤ scale α := by unfold scale; linarith
  have lo : 4 ≤ U.outer := by
    have h := adm.1
    cases he : U.inner with
    | none => rw [he] at h; change 3*scale α ≤ U.outer at h; linarith
    | some r =>
      rw [he] at h
      change scale α ≤ r ∧ 3*scale α ≤ U.outer-r at h
      linarith
  have bound := independenceAcrossAnnulus_aux_bounds A U adm (by linarith)
  apply independenceAcrossAnnulus_aux_frame A U lo _ bound
  intro r he
  have h := adm.1
  rw [he] at h
  change scale α ≤ r ∧ 3*scale α ≤ U.outer-r at h
  constructor <;> linarith

private theorem independenceAcrossAnnulus_aux_square (A : Central p b α) (w : ℝ × ℝ)
    (small : 2 ≤ w.1 ∧ w.1 + α ≤ 2*(A.Hc.h : ℝ)-1 ∧
       2 ≤ w.2 ∧ w.2 + α ≤ (A.Hc.h : ℝ)-1) :
    ∃ D ⊆ A.S, Square A.H.h α D ∧ D.Nonempty ∧
      ∀ v ∈ D, ∃ u ∈ sites A.Hc.h, v = A.d + u ∧ ‖coord u - w‖ ≤ (α : ℝ) := by
  let i := ⌈w.1⌉₊
  let j := ⌈w.2⌉₊
  have hx : 2 ≤ i := by
    have h : (2:ℝ) ≤ i := small.1.trans (Nat.le_ceil _)
    exact_mod_cast h
  have hy : 2 ≤ j := by
    have h : (2:ℝ) ≤ j := small.2.2.1.trans (Nat.le_ceil _)
    exact_mod_cast h
  have bx : i+α ≤ 2*A.Hc.h := by
    have h : (i:ℝ)+α ≤ 2*(A.Hc.h : ℝ) := by
      unfold i
      linarith [Nat.ceil_lt_add_one (by linarith [small.1] : 0 ≤ w.1)]
    exact_mod_cast h
  have by' : j+α ≤ A.Hc.h := by
    have h : (j:ℝ)+α ≤ (A.Hc.h : ℝ) := by
      unfold j
      linarith [Nat.ceil_lt_add_one (by linarith [small.2.2.1] : 0 ≤ w.2)]
    exact_mod_cast h
  let s := A.d + (i,j)
  let D := {v ∈ sites A.H.h | s.1 ≤ v.1 ∧ v.1 < s.1+α ∧ s.2 ≤ v.2 ∧ v.2 < s.2+α}
  have near (v) (hv : v ∈ D) :
      ∃ u ∈ sites A.Hc.h, v = A.d + u ∧ ‖coord u - w‖ ≤ (α : ℝ) := by
    let u := (v.1-A.d.1,v.2-A.d.2)
    simp only [D,s,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add] at hv
    have inside : i ≤ u.1 ∧ u.1 < i+α ∧ j ≤ u.2 ∧ u.2 < j+α := by
      dsimp only [u]
      omega
    refine ⟨u,?_,?_,?_⟩
    · simp only [u,sites,Set.mem_ofPred_eq,ne_eq,Prod.mk.injEq]
      dsimp only [u] at inside
      omega
    · apply Prod.ext <;> simp only [u,Prod.fst_add,Prod.snd_add] <;> omega
    have dist (a : ℝ) (n : ℕ) (ha : 2 ≤ a) (l : ⌈a⌉₊ ≤ n) (b : n < ⌈a⌉₊ + α) :
        |(n:ℝ) - a| ≤ (α : ℝ) := by
      have lo : a ≤ (n:ℝ) := Nat.ceil_le.mp l
      have hi : (n:ℝ) + 1 ≤ (⌈a⌉₊:ℝ) + α := by exact_mod_cast (show n+1 ≤ _ from b)
      rw [abs_of_nonneg (sub_nonneg.mpr lo)]
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a)]
    simp only [coord,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    exact ⟨dist _ _ small.1 inside.1 inside.2.1,
      dist _ _ small.2.2.1 inside.2.2.1 inside.2.2.2⟩
  have nonempty : D.Nonempty := by
    refine ⟨(A.d.1 + i, A.d.2 + j), ?_⟩
    have ha := A.parameters.2.2
    have h := A.subwall.2.2.2.1
    have k := A.subwall.2.2.2.2.1
    simp only [D, s, sites, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, ne_eq, Prod.mk.injEq]
    omega
  refine ⟨D,?_,⟨s,?_,?_,?_,?_,rfl⟩,nonempty,near⟩
  · intro v hv
    obtain ⟨u,hu,rfl,_⟩ := near v hv
    exact (A.margin u ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩).1
  all_goals
    have h := A.subwall.2.2.2.1
    have k := A.subwall.2.2.2.2.1
    simp only [s,Prod.fst_add,Prod.snd_add]
    omega

theorem independenceAcrossAnnulus_aux_dichotomy (A : Central p b α)
    (w : ℝ × ℝ) (small : 2 ≤ w.1 ∧ w.1 + α ≤ 2*(A.Hc.h : ℝ)-1 ∧
       2 ≤ w.2 ∧ w.2 + α ≤ (A.Hc.h : ℝ)-1)
    (half : ∀ u ∈ sites A.Hc.h, ‖coord u - w‖ ≤ (α : ℝ) → u ∈ box A.Hc.h (1/2)) :
    (∀ Q ∈ A.retained, ∀ z ∈ A.T, support z ⊆ Q → A.P z (A.H.vertex A.o) = 0) ∨
    ∃ Q ∈ A.retained, A.H.vertex A.o ∈ readsPart A.T A.P Q ∧
      ∃ u ∈ sites A.Hc.h, ‖coord u - w‖ ≤ (α : ℝ) ∧
        A.d + u ∈ active A.H A.T A.P Q {A.H.vertex A.o} := by
  rcases A.dichotomy with sparse | dense
  · left
    rintro Q ⟨hq,u,hu,act⟩ z hz hsub
    by_contra ne
    have h := (A.margin u ⟨⟨hu.1.1,hu.1.2.2.1⟩,hu.1.2.1,hu.1.2.2.2.1⟩).1
    exact Set.disjoint_left.mp sparse h (Set.mem_iUnion₂.mpr ⟨Q,⟨hq,z,hz,hsub,ne⟩,act⟩)
  obtain ⟨D,sub,sq,nonempty,near⟩ := independenceAcrossAnnulus_aux_square A w small
  obtain ⟨v,hv,hread⟩ := dense D sub sq nonempty
  obtain ⟨u,hu,rfl,le⟩ := near _ hv
  obtain ⟨Q,⟨hq,odd⟩,act⟩ := Set.mem_iUnion₂.mp hread
  obtain ⟨v,hown,hr,_⟩ := act.2
  refine .inr ⟨Q,⟨hq,u,half u hu le,act⟩,odd,u,hu,le,act.1,v,hown,hr,?_⟩
  intro eq
  change v = A.H.vertex A.o at eq
  have hm : v ∈ A.H.owns A.o := ⟨A.nearCorner.1,.inl eq⟩
  have same := independenceAcrossAnnulus_aux_owns _ hown hm
  exact A.groundOutside (.inl ⟨u,hu,
    (A.subwall.2.2.2.2.2.1 u hu).trans (congrArg A.H.vertex same)⟩)

theorem independenceAcrossAnnulus_aux_charge (A : Central p b α) (k : ZMod 2)
    (z : A.E → ZMod 2) (hz : z ∈ A.T) :
    (fun _ : A.Vtx ↦ k) ⬝ᵥ A.charge z = 0 - k * (A.P z (A.H.vertex A.o)) := by
  let o := A.H.vertex A.o
  have eq : A.charge z = A.P z - Pi.single o (A.P z o) := by
    funext v
    by_cases h : v = o
    · simp [Central.charge,h,o]
    simp [Central.charge,show v ≠ A.H.vertex A.o from h,Pi.single_eq_of_ne h]
  rw [eq,dotProduct_sub,dotProduct_single,dotProduct,← Finset.mul_sum,A.even _ hz,mul_zero]

end
end GroupOptimization.DeltaModularIP
end

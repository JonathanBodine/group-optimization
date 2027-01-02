import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexPieceDiameter
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRankTransfer
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRegionSupportsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {p b α p' : ℕ} {A : Central p b α} (P : Pieces A)

private theorem apexRegionSupports_aux_live (j : P.J) : ∃ y ∈ P.bar, y j ≠ 0 := by
  obtain ⟨_,⟨x,hx,ne⟩,ht⟩ := apexDeviceCompression_aux_test P j
  obtain ⟨y,hy⟩ := apexDeviceCompression_aux_expose P x hx
  exact ⟨y,(P.image _).mpr ⟨x,hx,hy⟩,by rw [ht x hx y hy]; exact ne⟩

private theorem apexRegionSupports_aux_device (i : Fin P.D.count)
    {Y : Set (Set A.R)} (hi : deviceSet P.D i ∈ Y)
    {B : Set P.J} (hs : Splits (proj P.bar (P.exposed Y)) (Subtype.val ⁻¹' B))
    (j k : (P.D.device i).marks)
    (hj : P.D.coord (.inr ⟨i,j⟩) ∈ B) : P.D.coord (.inr ⟨i,k⟩) ∈ B := by
  let m (t : (P.D.device i).marks) := P.D.coord (.inr ⟨i,t⟩)
  by_contra hk
  obtain ⟨f,_,hf⟩ := apexDeviceCompression_aux_marks P i j
  obtain ⟨g,_,hg⟩ := apexDeviceCompression_aux_marks P i k
  have ne : f - g ≠ 0 := by
    intro he
    have eq : j = k := Subtype.ext (by rw [← hf,← hg,sub_eq_zero.mp he])
    exact hk (eq ▸ hj)
  let l : (P.D.device i).marks := ⟨_,(apexDeviceCompression_aux_form P i (f-g) ne).2⟩
  have diff (y) (hy : y ∈ P.bar) : y (m l) = y (m j) - y (m k) := by
    obtain ⟨_,_,h⟩ := (P.image y).mp hy
    obtain ⟨_,z,_,hz⟩ := h.2 i
    rw [show y (m l) = _ from hz l,show y (m j) = _ from hz j,
      show y (m k) = _ from hz k,← hf,← hg]
    rfl
  have force (y) (hy : y ∈ P.bar) :
      B.indicator y (m l) = y (m j) := by
    obtain ⟨u,hu,eq⟩ := (exposedLinearForms_aux_split _ _).mp hs
      (read (ZMod 2) (Subtype.val : P.exposed Y → P.J) y) ⟨y,hy,rfl⟩
    have h (t) : u (m t) = B.indicator y (m t) := by
      have he := congrFun eq ⟨m t,show P.piece (m t) ∈ Y by
        simp only [m,Pieces.piece,Equiv.symm_apply_apply]; exact hi⟩
      simpa only [Set.indicator,Set.mem_preimage,read,LinearMap.coe_mk,AddHom.coe_mk] using he
    rw [← h,diff u hu,h,h,Set.indicator_of_mem (show m j ∈ B from hj),
      Set.indicator_of_notMem (show m k ∉ B from hk),sub_zero]
  by_cases hl : m l ∈ B
  · obtain ⟨y,hy,ne⟩ := apexRegionSupports_aux_live P (m k)
    have h := force y hy
    rw [Set.indicator_of_mem hl,diff y hy] at h
    exact ne (sub_eq_self.mp h)
  obtain ⟨y,hy,ne⟩ := apexRegionSupports_aux_live P (m j)
  exact ne ((force y hy).symm.trans (Set.indicator_of_notMem hl _))

private theorem apexRegionSupports_aux_saturated {Y : Set (Set A.R)} {B : Set P.J}
    (hs : Splits (proj P.bar (P.exposed Y)) (Subtype.val ⁻¹' B))
    {j k : P.J} (hj : j ∈ B) (mem : P.piece j ∈ Y) (eq : P.piece j = P.piece k) : k ∈ B := by
  obtain ⟨a|⟨i,a⟩,rfl⟩ := P.D.coord.surjective j <;>
    obtain ⟨b|⟨l,b⟩,rfl⟩ := P.D.coord.surjective k <;>
    simp only [Pieces.piece,Equiv.symm_apply_apply] at eq mem
  · have e : a = b := Subtype.ext (by simpa using eq)
    exact e ▸ hj
  · have h : P.D.tag a.val = some l := show a.val ∈ deviceSet P.D l from
      eq ▸ Set.mem_singleton a.val
    exact (Option.some_ne_none l (h.symm.trans a.property)).elim
  · have h : P.D.tag b.val = some i := show b.val ∈ deviceSet P.D i from
      eq.symm ▸ Set.mem_singleton b.val
    exact (Option.some_ne_none i (h.symm.trans b.property)).elim
  obtain rfl := P.devices.2.1 (Set.mem_univ i) (Set.mem_univ l) eq
  exact apexRegionSupports_aux_device P i mem hs a b hj

private theorem apexRegionSupports_aux_inseparable {E : Type} [Fintype E] (V : BinarySpace E)
    {C D : Set E} (hc : ProjectionComponent V D C) (T : Set E)
    (hs : Splits (proj V C) (Subtype.val ⁻¹' T)) (ne : (C ∩ T).Nonempty) : C ⊆ T := by
  let F := (Subtype.val : D → E) ⁻¹' C
  let H := (Subtype.val : D → E) ⁻¹' T
  have closed : ∀ x ∈ proj V D, (F ∩ H).indicator x ∈ proj V D := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := (exposedLinearForms_aux_split _ _).mp hs
      (read (ZMod 2) (Subtype.val : C → E) x) ⟨x,hx,rfl⟩
    have same : (F ∩ H).indicator (read (ZMod 2) Subtype.val x) =
        F.indicator (read (ZMod 2) Subtype.val y) := by
      funext i
      rw [← Set.indicator_indicator]
      by_cases hi : i.val ∈ C
      · rw [Set.indicator_of_mem (show i ∈ F from hi),Set.indicator_of_mem (show i ∈ F from hi)]
        simpa only [H,Set.indicator,Set.mem_preimage,read,LinearMap.coe_mk,AddHom.coe_mk] using
          (congrFun eq ⟨i.val,hi⟩).symm
      rw [Set.indicator_of_notMem (show i ∉ F from hi),Set.indicator_of_notMem (show i ∉ F from hi)]
    rw [same]
    exact hc.2.2.1 _ ⟨y,hy,rfl⟩
  obtain ⟨e,hc',ht⟩ := ne
  have eq : F ∩ H = F := hc.2.2.2 _ Set.inter_subset_left ⟨⟨e,hc.1 hc'⟩,hc',ht⟩ closed
  intro i hi
  exact (show (⟨i,hc.1 hi⟩ : D) ∈ F ∩ H by rw [eq]; exact hi).2

private theorem apexRegionSupports_aux_connected (Y : Set (Set A.R)) (hy : Y ⊆ P.family)
    (C : Set A.R) (ne : C.Nonempty) (cov : C ⊆ ⋃₀ Y)
    (meets : ∀ B ∈ Y, (B ∩ C).Nonempty)
    (tied : ∀ T, Splits (proj P.U C) (Subtype.val ⁻¹' T) → (C ∩ T).Nonempty → C ⊆ T) :
    PlaneWall.ConnectedSpace (proj P.bar (P.exposed Y)) := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨B,hb,_⟩ := cov he
  obtain ⟨j,hj⟩ := apexRegionSupports_aux_nonempty P (hy hb)
  refine ⟨⟨⟨j,show P.piece j ∈ Y by rw [hj]; exact hb⟩,trivial⟩,
    fun x hx ↦ by simpa using hx,?_⟩
  rintro R _ ⟨r,hr⟩ closed
  let L := (Subtype.val : P.exposed Y → P.J) '' R
  let Z := P.piece '' L
  let W := Y \ Z
  have hz : Z ⊆ Y := by
    rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
    exact i.property
  have union : Z ∪ W = Y := by unfold W; grind
  have dis : Disjoint Z W := Set.disjoint_left.mpr fun _ a b ↦ b.2 a
  have pre : (Subtype.val : P.exposed Y → P.J) ⁻¹' L = R :=
    Set.preimage_image_eq _ Subtype.val_injective
  have split : Splits (proj P.bar (P.exposed Y)) (Subtype.val ⁻¹' L) :=
    (exposedLinearForms_aux_split _ _).mpr (by rw [pre]; exact closed)
  have eq : P.exposed Z = L := by
    ext i
    constructor
    · rintro ⟨k,hk,hi⟩
      exact apexRegionSupports_aux_saturated P split hk (hz ⟨k,hk,rfl⟩) hi
    exact fun h ↦ ⟨i,h,rfl⟩
  have iff := ((apexRankTransfer P).2 Z (hz.trans hy) W
    (Set.sdiff_subset.trans hy) dis).1
  rw [union,eq] at iff
  obtain ⟨i,hi,hi'⟩ := meets (P.piece r.val) r.property
  have all := tied _ (apexPieceDiameter_aux_subsplit _ cov (iff.mpr split))
    ⟨i,hi',_,⟨r.val,⟨r,hr,rfl⟩,rfl⟩,hi⟩
  apply Set.eq_univ_of_forall
  intro t
  obtain ⟨i,hi,hi'⟩ := meets (P.piece t.val) t.property
  obtain ⟨S,hs,hiS⟩ := all hi'
  rw [← pre,← eq]
  change P.piece t.val ∈ Z
  rw [apexRankTransfer_aux_unique P (hy t.property) (hy (hz hs)) hi hiS]
  exact hs

private theorem apexRegionSupports_aux_whole :
    PlaneWall.ConnectedSpace (proj P.bar Set.univ) := by
  have cov : Set.univ ⊆ ⋃₀ P.family := fun e _ ↦ apexRankTransfer_aux_cover P e
  have eq : P.exposed P.family = Set.univ := Set.eq_univ_of_forall (apexRankTransfer_aux_member P)
  rw [← eq]
  refine apexRegionSupports_aux_connected P _ Set.Subset.rfl _ P.connected.1 cov ?_ ?_
  · intro B hb
    rw [Set.inter_univ]
    rcases show B ∈ PiecesOf P.U P.groups from hb with ⟨_,_,_,hc⟩|⟨e,_,rfl⟩
    · obtain ⟨i,hi⟩ := hc.1
      exact ⟨i.val,hi⟩
    exact Set.singleton_nonempty _
  intro T hs hn
  apply independenceAcrossAnnulus_aux_comp _ P.connected _ hn
  intro x hx
  obtain ⟨y,hy,eq⟩ := (exposedLinearForms_aux_split _ _).mp hs
    (read (ZMod 2) (Subtype.val : ↥(Set.univ : Set A.R) → A.R) x) ⟨x,hx,rfl⟩
  have same : T.indicator x = y := by
    funext i
    simpa only [Set.indicator,Set.mem_preimage,read,LinearMap.coe_mk,AddHom.coe_mk] using
      (congrFun eq ⟨i,trivial⟩).symm
  rwa [same]

private theorem apexRegionSupports_aux_nocut {W E : Type} (G : PlaneWall.Graph W E) (S : Set E)
    (hc : PlaneWall.ConnectedSpace (proj (cut G) S)) : NoCut G S := by
  have reach (B : Set W) (single : B.Subsingleton)
      (x) (hx : x ∈ ends G S \ B) (y) (hy : y ∈ ends G S \ B) :
      Joined G S (ends G S \ B) x y := by
    let D := ends G S \ B
    let X := {z | Joined G S D x z}
    let Y := {i : S | ∃ b, G i.val b ∈ X}
    have step (i : S) (hi : i ∈ Y) (b) (hb : G i.val b ∉ B) : G i.val b ∈ X := by
      obtain ⟨t,ht⟩ := hi
      rcases show b = t ∨ b = !t by cases b <;> cases t <;> simp with rfl|rfl
      · exact ht
      have h : G i.val (!t) ∈ D :=
        ⟨Set.mem_iUnion₂.mpr ⟨i.val,i.property,!t,rfl⟩,hb⟩
      exact ⟨hx,h,ht.2.2.tail ⟨ht.2.1,h,i.val,i.property,t,rfl,rfl⟩⟩
    have nonempty : Y.Nonempty := by
      obtain ⟨i,hi,b,hb⟩ := Set.mem_iUnion₂.mp hx.1
      exact ⟨⟨i,hi⟩,b,show G i b ∈ X by rw [hb]; exact ⟨hx,hx,.refl⟩⟩
    have all : Y = Set.univ := by
      refine hc.2.2 Y (Set.subset_univ _) nonempty ?_
      rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      have same : ∃ k, ∀ v ∈ B, a v = k := by
        rcases B.eq_empty_or_nonempty with h|⟨v,hv⟩
        · exact ⟨0,by simp [h]⟩
        exact ⟨a v,fun u hu ↦ congrArg a (single hu hv)⟩
      obtain ⟨k,hk⟩ := same
      let f := X.indicator (fun v ↦ a v - k)
      refine ⟨_,⟨f,rfl⟩,funext fun i ↦ ?_⟩
      change f (G i.val true) - f (G i.val false) = Y.indicator _ i
      by_cases hi : i ∈ Y
      · have eval (b) : f (G i.val b) = a (G i.val b) - k := by
          by_cases hb : G i.val b ∈ X
          · exact Set.indicator_of_mem hb _
          rw [show f (G i.val b) = 0 from Set.indicator_of_notMem hb _,
            hk _ (by_contra fun h ↦ hb (step i hi b h)),sub_self]
        rw [Set.indicator_of_mem hi,eval,eval,sub_sub_sub_cancel_right]
        rfl
      have zero (b) : f (G i.val b) = 0 :=
        Set.indicator_of_notMem (fun h ↦ hi ⟨b,h⟩) _
      rw [Set.indicator_of_notMem hi,zero,zero,sub_zero]
    obtain ⟨j,hj,b,hb⟩ := Set.mem_iUnion₂.mp hy.1
    have h : (⟨j,hj⟩ : S) ∈ Y := by rw [all]; trivial
    have hr := step ⟨j,hj⟩ h b (by change G j b ∉ B; rw [hb]; exact hy.2)
    exact hb ▸ (show G j b ∈ X from hr)
  obtain ⟨i,_⟩ := hc.1
  refine ⟨⟨⟨_,Set.mem_iUnion₂.mpr ⟨i.val,i.property,false,rfl⟩⟩,?_⟩,
    fun v _ ↦ reach {v} Set.subsingleton_singleton⟩
  simpa using reach ∅ Set.subsingleton_empty

private theorem apexRegionSupports_aux_contact {W E : Type} [Fintype W] [Fintype E] (G : PlaneWall.Graph W E)
    {I J : Set E} (li : Linked G I (ends G I)) (lj : Linked G J (ends G J))
    (hd : Disjoint I J) (hs : Splits (proj (cut G) (I ∪ J)) (Subtype.val ⁻¹' I)) :
    (ends G I ∩ ends G J).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro u hu v hv
  by_contra ne
  let a : W → ZMod 2 := Pi.single u 1
  obtain ⟨_,⟨f,rfl⟩,eq⟩ := (exposedLinearForms_aux_split _ _).mp hs
    (read (ZMod 2) (Subtype.val : ↥(I ∪ J) → E) (PlaneWall.gradient G a))
    ⟨_,⟨a,rfl⟩,rfl⟩
  have zero : f u = f v := by
    refine independenceAcrossAnnulus_aux_constant G f (fun e he _ _ ↦ ?_) (lj.2 u hu.2 v hv.2)
    exact (congrFun eq ⟨e,.inr he⟩).trans
      (Set.indicator_of_notMem (show (⟨e,.inr he⟩ : ↥(I ∪ J)) ∉ Subtype.val ⁻¹' I from
        Set.disjoint_right.mp hd he) _)
  have diff : (f-a) u = (f-a) v := by
    refine independenceAcrossAnnulus_aux_constant G (f-a) (fun e he _ _ ↦ ?_) (li.2 u hu.1 v hv.1)
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact (congrFun eq ⟨e,.inl he⟩).trans
      (Set.indicator_of_mem (show (⟨e,.inl he⟩ : ↥(I ∪ J)) ∈ Subtype.val ⁻¹' I from he) _)
  simp [a,zero,Pi.single_eq_of_ne (Ne.symm ne)] at diff

private theorem apexRegionSupports_aux_support (U : Region) (adm : Admissible A U)
    (mid : Admissible A U.middle) :
    PlaneWall.ConnectedSpace (proj P.bar (P.supportEdges U)) := by
  obtain ⟨D,hD,_⟩ := (connectivityOfRegion p b α).1 A U.middle mid
    (touching A U.middle) Set.Subset.rfl _ P.polarity
  obtain ⟨w,hw⟩ := hD.2.1
  have touch : w.val ∈ touching A U.middle := hD.1 hw
  have retain : touching A U ⊆ P.regionLabels U := by
    intro e he
    obtain ⟨Y,hy,hey⟩ := apexRankTransfer_aux_cover P e
    exact ⟨Y,⟨hy,e,hey,he⟩,hey⟩
  obtain ⟨C,hc,sub⟩ := (connectivityOfRegion p b α).1 A U adm _ retain P.U P.polarity
  refine apexRegionSupports_aux_connected P _ (fun _ h ↦ h.1) C ⟨_,sub touch⟩ ?_ ?_
    (apexRegionSupports_aux_inseparable _ hc)
  · intro i hi
    obtain ⟨B,hb,h⟩ := apexRankTransfer_aux_cover P i
    exact ⟨B,⟨hb,C,hc,sub,i,h,hi⟩,h⟩
  rintro B ⟨hb,E,he,sub',i,hi,hi'⟩
  have both := independenceAcrossAnnulus_aux_comp _ he.2 hc.2.2.1
    ⟨⟨w.val,hc.1 (sub touch)⟩,sub' touch,sub touch⟩
  exact ⟨i,hi,@both ⟨i,he.1 hi'⟩ hi'⟩

private theorem apexRegionSupports_aux_gap (h α p' : ℕ)
    {U V : Region} (hu : U ∈ insert (diskB h) (bands h α p'))
    (hv : V ∈ insert (diskB h) (bands h α p')) (ne : U ≠ V) (le : U.outer ≤ V.outer)
    (ha : 1 ≤ α) :
    U.c = V.c ∧ ∃ r, V.inner = some r ∧
      U.outer + 2*theta α + 9*scale α ≤ r ∧ r ≤ V.outer := by
  let g := 2*theta α + 9*scale α
  let t := 3*(theta α + 3*scale α)
  have ha' : (0 : ℝ) < α := by exact_mod_cast (show 0 < α from ha)
  have hs : 0 < scale α := by unfold scale; positivity
  have ht : 0 < theta α := by unfold theta; positivity
  have hg : 0 < g := by unfold g; positivity
  have hp : 0 < t := by unfold t; positivity
  have far (i : ℕ) (hi : 1 ≤ i) : (diskB h).outer < (band h α i).outer := by
    have h' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from hi)
    change _ < (diskB h).outer + i*g + i*t
    linarith [mul_pos h' hg,mul_pos h' hp]
  rcases hv with hv | ⟨k,⟨hk,_⟩,rfl⟩
  · subst V
    rcases hu with rfl|⟨i,⟨hi,_⟩,rfl⟩
    · exact (ne rfl).elim
    exact ((far i hi).not_ge le).elim
  have kg := le_mul_of_one_le_left hg.le (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have kt : ((k-1 : ℕ) : ℝ)*t ≤ (k : ℝ)*t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hp.le
  have gap : U.outer + g ≤ (diskB h).outer + k*g + (k-1 : ℕ)*t := by
    rcases hu with rfl | ⟨i,_,rfl⟩
    · exact (add_le_add le_rfl kg).trans (le_add_of_nonneg_right (by positivity))
    have lt : i < k := by
      by_contra! hki
      have hi := lt_of_le_of_ne hki (fun eq ↦ ne (by rw [eq]))
      have hi' : (k : ℝ) < i := by exact_mod_cast hi
      change (diskB h).outer + i*g + i*t ≤ (diskB h).outer + k*g + k*t at le
      linarith only [le,mul_lt_mul_of_pos_right hi' hg,mul_lt_mul_of_pos_right hi' hp]
    have lo : (i : ℝ) + 1 ≤ k := by exact_mod_cast lt
    have lo' : (i : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ k-1 by omega)
    change (diskB h).outer + i*g + i*t + g ≤ _
    linarith only [mul_le_mul_of_nonneg_right lo hg.le,mul_le_mul_of_nonneg_right lo' hp.le]
  refine ⟨?_,_,rfl,?_,add_le_add le_rfl kt⟩
  · rcases hu with rfl|⟨i,_,rfl⟩ <;> rfl
  rwa [add_assoc]

private theorem apexRegionSupports_aux_separate (S : Supports P p')
    (diam : ∀ Y ∈ P.family, ∀ u ∈ box A.Hc.h (1/4), u ∈ A.locations Y →
      ∀ v ∈ A.locations Y, ∀ w ∈ A.locations Y, ‖coord v - coord w‖ ≤ theta α)
    {U V : Region} (hu : U ∈ insert (diskB A.Hc.h) (bands A.Hc.h α p'))
    (hv : V ∈ insert (diskB A.Hc.h) (bands A.Hc.h α p')) (ne : U ≠ V) (le : U.outer ≤ V.outer)
    (li : Linked S.Γ (P.supportEdges U) (ends S.Γ (P.supportEdges U)))
    (lj : Linked S.Γ (P.supportEdges V) (ends S.Γ (P.supportEdges V))) :
    Disjoint (P.regionPieces U) (P.regionPieces V) ∧
      (ends S.Γ (P.supportEdges U) ∩ ends S.Γ (P.supportEdges V)).ncard ≤ 1 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast (show 0 < α from A.parameters.2.2)
  have hs : 0 < scale α := by unfold scale; positivity
  have ht : 0 < theta α := by unfold theta; positivity
  obtain ⟨eq,r,hr,gap,upper⟩ := apexRegionSupports_aux_gap _ _ _ hu hv ne le A.parameters.2.2
  let R : Region := ⟨V.c,some (U.outer + theta α),U.outer + theta α + 9*scale α⟩
  have adm : Admissible A R := by
    have lo := (S.fit _ hu).2.1
    have low : scale α ≤ U.outer := by
      cases h : U.inner with
      | none => rw [h] at lo; change 3 * scale α ≤ U.outer at lo; linarith
      | some t =>
        rw [h] at lo
        change scale α ≤ t ∧ 3 * scale α ≤ U.outer - t at lo
        linarith
    refine ⟨⟨?_,?_⟩,fun x hx ↦ (S.fit _ hv).2.2 x (hx.trans ?_)⟩ <;>
      (try dsimp only [R]) <;> linarith
  have insideU : ⋃₀ P.regionPieces U ⊆ inside A R := by
    rintro e ⟨Y,hy,he⟩
    obtain ⟨f,hf,u,hm,h⟩ := (apexRegionSupports_aux_meets P U (S.fit _ hu).2).2 _ hy
    have atU : u ∈ A.locations Y := Set.mem_iUnion₂.mpr ⟨f,hf,hm⟩
    have left : ‖coord u - V.c‖ ≤ U.outer := by rw [← eq]; exact h.1.2
    refine ⟨_,rfl,fun v hv ↦ ⟨(independenceAcrossAnnulus_aux_sites A e).2 hv,?_⟩⟩
    have near := diam _ hy.1 u ((S.fit _ hu).1 h) atU v (Set.mem_iUnion₂.mpr ⟨e,he,hv⟩) u atU
    have t := dist_triangle (coord v) (coord u) V.c
    simp only [dist_eq_norm] at t
    change ‖coord v - V.c‖ ≤ U.outer + theta α
    linarith only [near,t,left]
  have outsideV : ⋃₀ P.regionPieces V ⊆ outside A R := by
    rintro e ⟨Y,hy,he⟩
    obtain ⟨f,hf,u,hm,h⟩ := (apexRegionSupports_aux_meets P V (S.fit _ hv).2).2 _ hy
    have atV : u ∈ A.locations Y := Set.mem_iUnion₂.mpr ⟨f,hf,hm⟩
    have right : r < ‖coord u - V.c‖ := by
      apply lt_of_not_ge
      intro bound
      apply h.2
      rw [hr]
      exact ⟨h.1.1,bound⟩
    apply Set.disjoint_left.mpr
    intro v hloc close
    have near := diam _ hy.1 u ((S.fit _ hv).1 h) atV u atV v (Set.mem_iUnion₂.mpr ⟨e,he,hloc⟩)
    have t := dist_triangle (coord u) (coord v) V.c
    simp only [dist_eq_norm] at t
    have far : ‖coord v - V.c‖ ≤ U.outer + theta α + 9*scale α := close.2
    linarith only [near,t,right,far,gap]
  have sep : Disjoint (⋃₀ P.regionPieces V) (inside A R) := by
    apply Set.disjoint_left.mpr
    rintro e he ⟨s,h,sub⟩
    have same : U.outer + theta α = s := Option.some.inj h
    obtain ⟨u,hu⟩ := (independenceAcrossAnnulus_aux_sites A e).1
    exact Set.disjoint_left.mp (outsideV he) hu ⟨(sub hu).1,(sub hu).2.trans
      (show s ≤ U.outer + theta α + 9*scale α by linarith)⟩
  have dis : Disjoint (P.regionPieces U) (P.regionPieces V) := by
    apply Set.disjoint_left.mpr
    rintro Y hY hY'
    obtain ⟨e,he,_⟩ := (apexRegionSupports_aux_meets P U (S.fit _ hu).2).2 _ hY
    exact Set.disjoint_left.mp sep ⟨Y,hY',he⟩ (insideU ⟨Y,hY,he⟩)
  refine ⟨dis,apexRegionSupports_aux_contact S.Γ li lj
    (Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp dis a b) ?_⟩
  have split := apexPieceDiameter_aux_project P.U insideU Set.subset_union_left
    (outsideV.trans Set.subset_union_right) sep
    (independenceAcrossAnnulus A R rfl adm _ P.polarity)
  rw [← Set.sUnion_union] at split
  have sp := ((apexRankTransfer P).2 (P.regionPieces U) (fun _ h ↦ h.1)
    (P.regionPieces V) (fun _ h ↦ h.1) dis).1.mp split
  rw [S.represents] at sp
  exact sp

end

/-- Theorem 8.14, Claim 7 (Supports of regions). Under the standing assumptions
through Step 10 for large central walls, the support cut spaces are connected.
The supports and Γ₀ without isolates are connected without cut vertices.
Different regions use disjoint families of pieces and share at most one vertex. -/
theorem apexRegionSupports (p b α p' : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A)
      (S : Supports P p'),
      let regions := insert (diskB h) (bands h α p')
      (∀ U ∈ regions, let J := P.supportEdges U
                      proj P.bar J = cutOn S.Γ J ∧ PlaneWall.ConnectedSpace (proj P.bar J) ∧
                      NoCut S.Γ J) ∧
      NoCut S.Γ Set.univ ∧
      ∀ U ∈ regions, ∀ U' ∈ regions, U ≠ U' →
        Disjoint (P.regionPieces U) (P.regionPieces U') ∧
        (ends S.Γ (P.supportEdges U) ∩ ends S.Γ (P.supportEdges U')).ncard ≤ 1 := by
  by_cases ha : 1 ≤ α
  swap
  · exact Filter.Eventually.of_forall fun _ A ↦ False.elim (ha A.parameters.2.2)
  filter_upwards [apexPieceDiameter p b α,apexRegionSupports_aux_bands α p' ha,
    Filter.eventually_ge_atTop (100*(900*α))] with h hd bandsFit large
  intro A he P S
  subst h
  let regions := insert (diskB A.Hc.h) (bands A.Hc.h α p')
  have conn (U) (hu : U ∈ regions) :
      PlaneWall.ConnectedSpace (proj P.bar (P.supportEdges U)) := by
    have adm := (S.fit U hu).2
    apply apexRegionSupports_aux_support P U adm
    rcases hu with rfl|hb
    · have low : 900*α ≤ A.Hc.h / 100 := by omega
      have lo : 900*(α : ℝ) ≤ (diskB A.Hc.h).outer := by
        unfold diskB; dsimp; exact_mod_cast low
      refine ⟨?_,fun x hx ↦ adm.2 x (hx.trans ?_)⟩
      · change 3 * scale α ≤ (diskB A.Hc.h).outer / 3
        unfold scale
        linarith
      change (diskB A.Hc.h).outer / 3 + scale α ≤ (diskB A.Hc.h).outer + scale α
      linarith [show 0 ≤ (diskB A.Hc.h).outer from Nat.cast_nonneg _]
    obtain ⟨_,_,hc,⟨r,hr,lo,_,_,thick⟩,ho,_⟩ := bandsFit U hb
    refine ⟨?_,fun x hx ↦ adm.2 x ?_⟩
    · rw [hr]
      exact ⟨lo,thick⟩
    rw [hc] at hx
    exact hx.trans (add_le_add_left ho _)
  have nc (U) (hu : U ∈ regions) : NoCut S.Γ (P.supportEdges U) :=
    apexRegionSupports_aux_nocut S.Γ _ (S.represents ▸ conn U hu)
  refine ⟨fun U hu ↦ ⟨?_,conn U hu,nc U hu⟩,apexRegionSupports_aux_nocut S.Γ _
    (S.represents ▸ apexRegionSupports_aux_whole P),?_⟩
  · rw [S.represents,apexRegionSupports_aux_cut]
  intro U hu V hv ne
  have sep {U V : Region} := apexRegionSupports_aux_separate P S (U := U) (V := V)
    (fun Y hy u h a ↦ (hd A rfl P Y hy u h a).2)
  rcases le_total U.outer V.outer with le|le
  · exact sep hu hv ne le (nc U hu).1 (nc V hv).1
  obtain ⟨dis,card⟩ := sep hv hu ne.symm le (nc V hv).1 (nc U hu).1
  exact ⟨dis.symm,by rw [Set.inter_comm]; exact card⟩

end GroupOptimization.DeltaModularIP
end

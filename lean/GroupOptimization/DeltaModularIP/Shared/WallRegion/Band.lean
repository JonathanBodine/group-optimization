import GroupOptimization.DeltaModularIP.Shared.Brick.Width
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.GridBounds
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Slice

/-! # Mask and width transport through protected projections -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Replication Clique
open scoped Classical

theorem closedMask :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {E : Type} (U : Space E) (D A : Set E),
      Mask U D A ↔ Clique.ClosedOn (project U D) (Subtype.val ⁻¹' A) := by
  intro E U D A
  have same (x : Bits E) : (Subtype.val ⁻¹' A).indicator (restrictCoords (ZMod 2) D x) =
      restrictCoords (ZMod 2) D (A.indicator x) := by
    funext i
    by_cases h : i.val ∈ A <;> simp [restrictCoords,Set.indicator,h]
  constructor
  · rintro mask _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := mask x hx
    rw [same]
    exact mem_project.mpr ⟨y,hy,funext fun i ↦ eq i i.property⟩
  intro closed x hx
  have mem := closed _ (mem_project.mpr ⟨x,hx,rfl⟩)
  rw [same] at mem
  obtain ⟨y,hy,eq⟩ := mem_project.mp mem
  exact ⟨y,hy,fun e he ↦ congrFun eq ⟨e,he⟩⟩

variable {E : Type} {U : Space E} {A D : Set E}

/-- Separation from the exterior allows a lift supported inside the larger set. -/
private theorem section_read (sub : A ⊆ D) (apart : Apart U A Dᶜ) :
    copies (sectionSpace U D) (Set.inclusion sub) = project U A := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,_,rfl⟩ := mem_sectionSpace.mp hz
    exact mem_project.mpr ⟨x,hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq,zero⟩ := apart x hx
  exact mem_copies.mpr ⟨_,mem_sectionSpace.mpr
    ⟨y,hy,funext fun i ↦ zero i i.property,rfl⟩,funext fun i ↦ eq i i.property⟩

private theorem project_width [Fintype E] {V : Space D} (sub : A ⊆ D)
    (eq : copies V (Set.inclusion sub) = project U A) :
    branchWidth (project U A) ≤ branchWidth V := by
  rw [← eq]
  exact ((Minor.refl : Minor V V).has.read_inj (Set.inclusion_injective sub)).branchWidth_le

theorem stable :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {E : Type} [Fintype E] (U L : Space E) (D A : Set E), Device.Polarity U L →
      A ⊆ D → Apart U A Dᶜ →
      (∀ S, Mask L D S → Mask U A S) ∧ branchWidth (project U A) ≤ branchWidth (project L D) := by
  intro E _ U L D A polarity sub apart
  rcases polarity with rfl | rfl
  · refine ⟨fun S mask x hx ↦ ?_,project_width sub ?_⟩
    · obtain ⟨y,hy,eq⟩ := mask x hx
      exact ⟨y,hy,fun e he ↦ eq e (sub he)⟩
    exact copies_comp L Subtype.val (Set.inclusion sub)
  have eq : dual (project (dual U) D) = sectionSpace U D := by rw [dual_project,dual_dual]
  have read := section_read sub apart
  constructor
  · intro S mask
    have closed := (closedMask _ _ _).mp mask
    have inside : ClosedOn (sectionSpace U D) (Subtype.val ⁻¹' S) := by
      rw [← eq]
      intro x hx
      refine mem_dual.mpr fun y hy ↦ ?_
      rw [Device.Words.dot]
      exact mem_dual.mp hx _ (closed y hy)
    rw [closedMask,← read]
    rintro _ ⟨x,hx,rfl⟩
    refine mem_copies.mpr ⟨_,inside x hx,?_⟩
    funext i
    by_cases h : i.val ∈ S <;> simp [Set.indicator,Set.inclusion,h]
  rw [← branchWidth_dual (project (dual U) D),eq]
  exact project_width sub read

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A direct split cannot separate the steps of a subdivided wall -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Subdivision Wall Brick
open scoped Classical

theorem monochrome :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable TableRegion Tracks PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (r : ℕ) (d : Link r → ℕ)
      (f : Steps d → E) (S : Set E), 2 ≤ r → Injective f →
      copies U f = paths (ZMod 2) (lo r) (hi r) d → Mask U (Set.range f) S →
        Set.range f ⊆ S ∨ Set.range f ⊆ Sᶜ := by
  intro E _ U r d f S high inj eq mask
  obtain ⟨v,e,placed,drawn⟩ := Brick.place r
  let b (j : Tile r) := Set.range (e j)
  have size (j) : (b j).ncard ≤ 6 := by
    unfold b
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  obtain ⟨arr,parts⟩ := expand _ _ 6 b d f inj (meet r v e placed drawn) size
    (cover r high v e placed drawn)
  have det : Detects U (expanded f b) shade := by
    apply detect
    apply lift U (fun j ↦ Sigma.fst ⁻¹' b j) shade f inj
    rw [eq]
    exact series _ _ b shade Sigma.fst (fun i ↦ ⟨⟨i,0⟩,rfl⟩)
      (pathDual (lo r) (hi r) d) (hex _ _ e v shade (colour r v e placed drawn))
  have none : mixed (expanded f b) S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨z,hz,sub,x,hx,one,_⟩ := det S j hj
    obtain ⟨y,hy,agree⟩ := mask x hx
    have same : z ⬝ᵥ S.indicator x = z ⬝ᵥ y := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : z i = 0
      · rw [hi,zero_mul,zero_mul]
      obtain ⟨k,_,hk⟩ := sub (show i ∈ Function.support z from hi)
      rw [agree i ⟨k,hk⟩]
    rw [same,dotProduct_comm,mem_dual.mp hz y hy] at one
    exact zero_ne_one one
  have miss (A : Set E) (sparse : Sparse (expanded f b) A 0) : Set.range f ⊆ Aᶜ := by
    have empty := fewHits _ _ _ _ _ parts A _ sparse
    rintro _ ⟨k,rfl⟩ hk
    have pos : 0 < (hit (strands f) A).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨k.1,f k,⟨k,rfl,rfl⟩,hk⟩
    simp only [zero_mul] at empty
    exact pos.not_ge empty
  rcases majority _ _ _ arr S 0 (by rw [none,Set.ncard_empty]) (by omega) (by omega) with h|h
  · exact .inr (miss S h)
  exact .inl (by simpa using miss Sᶜ h)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Passing a direct split in either polarity to a protected wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem shielded :
    ∀ a m t (P : Panel a m t) (L : Space P.Labels) (D A : Set P.Labels),
      Device.Polarity P.R L → P.shields D A →
        (∀ S, Mask L D S → Mask P.R A S) ∧
          branchWidth (project P.R A) ≤ branchWidth (project L D) := by
  intro a m t P L D A pol safe
  exact stable P.R L D A pol safe.1 (primal a m t P A _ safe.2)

theorem shield {D : Set P.Labels} {X : Set (Site P.r)} (incl : P.touches X ⊆ D) :
    P.shields D (P.withinSet X) := by
  constructor
  · intro e he
    obtain ⟨v,hv⟩ := (located a m t P e).1
    exact incl ⟨v,hv,he hv⟩
  rw [sites,sites]
  apply Set.disjoint_left.mpr
  intro u hu hv
  obtain ⟨e,he,mem⟩ := Set.mem_iUnion₂.mp hu
  obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp hv
  exact hj (incl ⟨u,h,he mem⟩)

theorem Mask.mono {U : Space E} {D B S : Set E} (mask : Mask U D S)
    (sub : B ⊆ D) : Mask U B S := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mask x hx
  exact ⟨y,hy,fun i hi ↦ h i (sub hi)⟩

theorem Mask.compl {U : Space E} {D S : Set E} (mask : Mask U D S) :
    Mask U D Sᶜ := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mask x hx
  refine ⟨x-y,U.sub_mem hx hy,fun i hi ↦ ?_⟩
  rw [Pi.sub_apply,h i hi]
  by_cases mem : i ∈ S <;> simp [mem]

theorem attach :
    ∀ a m t (P : Panel a m t) (W : Window P) (S : Set P.Labels),
      Mask P.R (P.withinSet W.tiles) S → W.streets ⊆ Sᶜ →
        ∀ i ∈ P.physical S, ¬ W.links (P.q i) := attach_of_equalized equalized

private theorem align_out {W : Window P} {S : Set P.Labels}
    (mask : Mask P.R (P.withinSet W.tiles) S) (out : W.streets ⊆ Sᶜ)
    {e : P.Labels} (rel : W.related e) : e ∈ Sᶜ := by
  rcases rel with he | ⟨i,eq,links⟩
  · exact out he
  exact fun he ↦ attach a m t P W S mask out i ⟨e,he,eq⟩ links

theorem alignment :
    ∀ a m t (P : Panel a m t) (W : Window P) (L : Space P.Labels) (D A : Set P.Labels),
      Device.Polarity P.R L → P.touches W.tiles ⊆ D → A ⊆ D →
      (∀ e ∈ A, W.related e) →
        Together L D A ∧ ∀ w, 1 ≤ w → Brick.height w ≤ W.h → w < branchWidth (project L D) := by
  intro a m t P W L D A pol broad sub rel
  obtain ⟨inj,eq,_,inc,_⟩ := drawn a m t P W
  obtain ⟨transfer,le⟩ := shielded a m t P L D _ pol (shield broad)
  refine ⟨⟨sub,?_⟩,?_⟩
  · intro S split
    have mask := transfer S split
    rcases monochrome P.R W.h _ W.edges S W.high inj eq (mask.mono inc) with h|h
    · left
      intro e he
      have off := align_out (W := W) mask.compl (by rwa [compl_compl]) (rel _ he)
      simpa using off
    exact .inr fun e he ↦ align_out (W := W) mask h (rel _ he)
  intro w pos high
  apply lt_of_lt_of_le _ le
  apply Brick.interiorWidth _ W.h w pos high
  let f : Steps (P.D ∘ W.l) → ↥(P.withinSet W.tiles) :=
    fun i ↦ ⟨W.edges i,inc (Set.mem_range_self _)⟩
  refine .inl ⟨P.D ∘ W.l,f,fun i j h ↦ inj (congrArg Subtype.val h),?_⟩
  exact (copies_comp P.R Subtype.val f).trans eq

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Connectivity of a full panel and of the central labels in a disk -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem disk :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels) (c : Site P.r) (u : ℕ)
      (D : Set P.Labels), 4*(a+m+10) ≤ u → P.deep c (80*u) → Device.Polarity P.R L →
      P.touches (ball c (80*u)) ⊆ D →
        Together L D (P.touches (ball c u)) ∧
          ∀ w, 1 ≤ w → Brick.height w ≤ 8*u → w < branchWidth (project L D) := disk_of_alignment alignment

theorem universal :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels), 4*(a+m+10) ≤ t → Device.Polarity P.R L →
      Together L Set.univ Set.univ := universal_of_alignment alignment

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Joining disks across a band using the labels at adjacent sites -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall Relations
open scoped Classical

theorem overlap :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels) (D : Set P.Labels) (X : Set (Site P.r)),
      X ⊆ P.interior →
      (∀ w : Bits (Site P.r),
        (∀ i, lo P.r i ∈ X → hi P.r i ∈ X → w (lo P.r i) = w (hi P.r i)) →
        ∃ b, ∀ v ∈ X, w v = b) →
      (∀ v ∈ X, Together L D (P.touches (ball v 1))) →
        Together L D (P.touches X) := by
  intro a m t P L D X inside tie localTie
  have center (v) (e) (he : v ∈ P.loc e) : e ∈ P.touches (ball v 1) :=
    ⟨v,he,by simp [ball,far,within,close]⟩
  constructor
  · rintro e ⟨v,he,hv⟩
    exact (localTie v hv).1 (center v e he)
  intro S mask
  let w : Bits (Site P.r) := fun v ↦ if P.touches (ball v 1) ⊆ S then 1 else 0
  have side (v) (hv : v ∈ X) (e) (he : e ∈ P.touches (ball v 1)) :
      w v = if e ∈ S then 1 else 0 := by
    rcases (localTie v hv).2 S mask with sub|sub
    · simp [w,sub,sub he]
    have outside : e ∉ S := sub he
    have no : ¬ P.touches (ball v 1) ⊆ S := fun h ↦ outside (h he)
    simp [w,no,outside]
  have edge (i : Link P.r) (loX : lo P.r i ∈ X) (hiX : hi P.r i ∈ X) :
      w (lo P.r i) = w (hi P.r i) := by
    obtain ⟨e,he⟩ := occupied a m t P _ (inside loX)
    have near : lo P.r i ∈ ball (hi P.r i) 1 := by
      have adj := (wallSteps P.r _ _).mp ⟨i,rfl,rfl⟩
      simp only [ball,Set.mem_ofPred_eq,far,within,close]
      omega
    exact (side _ loX e (center _ e he)).trans (side _ hiX e ⟨_,he,near⟩).symm
  obtain ⟨b,same⟩ := tie w edge
  by_cases h : b = 1
  · left
    rintro e ⟨v,he,hv⟩
    have eq := (same v hv).symm.trans (side v hv e (center v e he))
    by_contra miss
    simp [h,miss] at eq
  right
  rintro e ⟨v,he,hv⟩ mem
  exact h ((same v hv).symm.trans ((side v hv e (center v e he)).trans (ite_eq_left mem)))

theorem band_of_longBelt (long : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ r u (c : Site r), 10 ≤ u → depth c (128*u) →
      ∀ w : Bits (Site r),
      (∀ i, lo r i ∈ ring c (2*u) (96*u) → hi r i ∈ ring c (2*u) (96*u) →
        w (lo r i) = w (hi r i)) →
      ∃ b, ∀ v ∈ ring c (2*u) (96*u), w v = b)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels) (c : Site P.r) (u : ℕ)
      (D : Set P.Labels), 80 * start a m ≤ u → P.deep c (128*u) → Device.Polarity P.R L →
      P.touches (ring c u (128*u)) ⊆ D →
        Together L D (P.touches (ring c (2*u) (96*u))) := by
  intro a m t P L c u D size deep pol sub
  have pos : 10 ≤ start a m := by unfold start; omega
  refine overlap a m t P L D _ ?_ (long _ u c (by omega) deep.1) ?_
  · intro v hv
    have near := hv.1
    apply deep.2
    unfold far within close at near ⊢
    omega
  intro v hv
  simp only [ring,Set.mem_ofPred_eq,far,within,close] at hv
  have room : P.deep v (80 * start a m) := by
    constructor
    · have bounds := deep.1
      unfold depth at bounds ⊢
      omega
    intro z hz
    apply deep.2
    unfold far within close at hz ⊢
    omega
  have incl : P.touches (ball v (80 * start a m)) ⊆ D := by
    rintro e ⟨z,he,hz⟩
    apply sub
    refine ⟨z,he,?_⟩
    simp only [ball,ring,Set.mem_ofPred_eq,far,within,close] at hz ⊢
    omega
  have together := (disk a m t P L v (start a m) D le_rfl room pol incl).1
  have small : P.touches (ball v 1) ⊆ P.touches (ball v (start a m)) := by
    rintro e ⟨z,he,hz⟩
    refine ⟨z,he,?_⟩
    simp only [ball,Set.mem_ofPred_eq,far,within,close] at hz ⊢
    omega
  exact ⟨small.trans together.1,fun S mask ↦ (together.2 S mask).imp small.trans small.trans⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Labels meeting the middle of a square band stay in one component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem band :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels) (c : Site P.r) (u : ℕ)
      (D : Set P.Labels), 80 * start a m ≤ u → P.deep c (128*u) → Device.Polarity P.R L →
      P.touches (ring c u (128*u)) ⊆ D →
        Together L D (P.touches (ring c (2*u) (96*u))) := band_of_longBelt longBelt

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A minimal whole mask containing a coherent set of labels -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Relations

private theorem compose_mask {E : Type} {U : Space E} {D S T : Set E}
    (outer : Mask U D S) (inner : Mask U S T) : Mask U D (S ∩ T) := by
  intro x hx
  obtain ⟨y,hy,read⟩ := inner x hx
  obtain ⟨z,hz,out⟩ := outer y hy
  refine ⟨z,hz,fun i hi ↦ ?_⟩
  rw [out i hi]
  by_cases mem : i ∈ S
  · by_cases h : i ∈ T <;> simp [mem,h,read i mem]
  simp [mem]

theorem refocus :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication Block QuotientDevice in
    ∀ {E C : Type} [Fintype C] (U : Space E) (t : E → C) (X Y : Set C),
      Joins U t X Y → ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Joins U t Z Z := by
  intro E C _ U t X Y joined
  let family := {Z : Set C | Y ⊆ Z ∧ Z ⊆ X ∧ Mask U (t ⁻¹' X) (t ⁻¹' Z)}
  have self : X ∈ family :=
    ⟨joined.1,Set.Subset.rfl,fun x hx ↦ ⟨x,hx,fun _ hi ↦ (Set.indicator_of_mem hi x).symm⟩⟩
  obtain ⟨Z,⟨sub,inside,outer⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite
    ⟨X,self⟩
  have force (W : Set C) (mask : Mask U (t ⁻¹' Z) (t ⁻¹' W)) (inc : Y ⊆ W) : Z ⊆ W := by
    have small : Z ∩ W ∈ family :=
      ⟨Set.subset_inter sub inc,Set.inter_subset_left.trans inside,compose_mask outer mask⟩
    have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (least _ small)
    exact eq.symm.subset.trans Set.inter_subset_right
  refine ⟨Z,sub,inside,Set.Subset.rfl,?_⟩
  intro W mask
  rcases joined.2 (Z ∩ W) (compose_mask outer mask) with yes|no
  · exact .inl (force W mask (yes.trans Set.inter_subset_right))
  exact .inr (force Wᶜ mask.compl (fun _ h hw ↦ no h ⟨sub h,hw⟩))

theorem coherent :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication Block QuotientDevice in
    ∀ {E C : Type} (U : Space E) (t : E → C) (X : Set C) (A : Set E),
      Together U (t ⁻¹' X) A → Joins U t X (t '' A) := by
  intro E C U t X A together
  refine ⟨Set.image_subset_iff.mpr together.1,?_⟩
  intro Z mask
  rcases together.2 _ mask with left|right
  · exact .inl (Set.image_subset_iff.mpr left)
  exact .inr (Set.image_subset_iff.mpr right)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Projections on connected unions of marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block QuotientDevice

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {X Y Z : Set C} {S T D : Set E} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem whole :
    ∀ {E M C : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
      (t : E → C) (s : M → C), Reflects U V t s → Together U Set.univ Set.univ →
        Together V Set.univ Set.univ := by
  intro E M C _ _ U V t s model conn
  have part := coherent U t (Set.range t) Set.univ (by simpa using conn)
  rw [Set.image_univ] at part
  have eq : s ⁻¹' Set.range t = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ model.uses (Set.mem_range_self i)
  simpa only [eq] using model.joins _ part

theorem components_of_reflect (map : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
      (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      QuotientDevice.Clean U t → Shows U t s f → Reflects U (U.map f) t s)) :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
      (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      QuotientDevice.Clean U t → Shows U t s f → ∀ X Y, Joins U t X Y →
      ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Together (U.map f) (s ⁻¹' Z) (s ⁻¹' Z) := by
  intro E M C _ _ _ U t s f clean shows X Y joined
  obtain ⟨Z,sub,bound,part⟩ := refocus U t X Y joined
  exact ⟨Z,sub,bound,(map U t s f clean shows).joins _ part⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

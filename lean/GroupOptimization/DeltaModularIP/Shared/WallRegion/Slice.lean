import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.Fringe.Mask
import GroupOptimization.DeltaModularIP.Shared.Grid.FewTypes
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Belt

/-! # A common potential on the exterior of a translated wall -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Relations Subdivision Tracks Wall PortCut Patchwork

theorem Placed.owner_node {r s x y : ℕ} {p : Site s → Site r} {l : Link s → Link r}
    (place : Placed x y p l) (D : Link r → ℕ) (v : Tracks.Mark (D ∘ l)) :
    owner D (node D p l v) = p (owner (D ∘ l) v) := by
  cases v with
  | inl => rfl
  | inr i => exact place.left i.1

theorem shared :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication PotentialTable TableRegion Perimeter in
    open Fringe in
    ∀ r x y t (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
      20 ≤ t → Placed x y p l → ∃ c : Mark D, ∀ u : Bits (Mark D),
      (∀ e ∈ fringe D t l, diff (ZMod 2) (source (lo r) D) (target (hi r) D) u e = 0) →
      ∀ v ∈ Set.range (node D p l), owner D v ∉ middleBox r x y t → u v = u c := by
  intro r x y t D p l ht place
  have size : 10 ≤ 12*t := by omega
  obtain ⟨o,remote⟩ := corner _ size
  obtain ⟨_,_,left,right,_⟩ := restrict _ _ _ _ D p l place
  let c := node D p l (.inl o)
  refine ⟨c,?_⟩
  rintro u zero _ ⟨v,rfl⟩ away
  let w : Bits (Tracks.Mark (D ∘ l)) := fun a ↦ u (node D p l a) - u c
  apply sub_eq_zero.mp
  refine exterior (12*t) 0 (4*t) (4*t) (D ∘ l) (fun _ : Unit ↦ 10*t) o
    size remote (fun _ ↦ by unfold room; omega) w (sub_self _) ?_ v ?_
  · intro e he
    have free : step D l e ∈ fringe D t l :=
      ⟨e,fun h ↦ he (Set.mem_iUnion.mpr ⟨(),h⟩),rfl⟩
    have eq := zero _ free
    change u (target (hi r) D (step D l e)) - u (source (lo r) D (step D l e)) = 0 at eq
    rw [right,left,sub_eq_zero] at eq
    change w (target (hi (12*t)) (D ∘ l) e) - w (source (lo (12*t)) (D ∘ l) e) = 0
    unfold w
    rw [eq,sub_self]
  intro hit
  obtain ⟨_,near⟩ := Set.mem_iUnion.mp hit
  apply away
  rw [place.owner_node]
  simp only [Set.mem_preimage,hood,Set.mem_ofPred_eq] at near
  simp only [middleBox,square,Set.mem_ofPred_eq,place.column,place.level]
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Verifying the fringe hypothesis in the translated rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

theorem boundary :
    ∀ {F H : Type} (r x y t k : ℕ) (D : Link r → ℕ)
      (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
      (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r),
      k+20 ≤ t → Placed x y p l → o ∉ middleBox r x y t →
      Patch D T q (middleBox r x y t) o k →
        ∃ c, Rim (source (lo r) D) (target (hi r) D) T q (.inl o)
          (touched D T q (middleBox r x y t)) (Set.range (step D l)) (fringe D t l)
          (Set.range (node D p l)) c := by
  intro F H r x y t k D p l T q o size pl out patch
  obtain ⟨c,all⟩ := shared r x y t D p l (by omega) pl
  obtain ⟨_,_,left,right,_⟩ := restrict r _ x y D p l pl
  refine ⟨c,?_,?_,?_,?_⟩
  · rintro e ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  · rintro e ⟨i,rfl⟩
    exact ⟨⟨_,(left i).symm⟩,_,(right i).symm⟩
  · rintro h ⟨P,hP,w,a,active⟩ v ne use
    have wn : w ≠ .inl o := by
      rintro rfl
      change o = P at a
      exact out (a.symm ▸ hP)
    have near := patch h ⟨P,hP,w,a,active⟩ P (owner D v) ⟨w,wn,a,active⟩ ⟨v,ne,rfl,use⟩
    exact inside r x y t k D p l size pl P hP v near
  intro u hu
  constructor
  · intro e he
    obtain ⟨lo',hi'⟩ := omitted r x y t D p l (by omega) pl e he
    exact ⟨fun h ↦ all u hu _ h lo',fun h ↦ all u hu _ h hi'⟩
  intro h miss v mem _ active
  exact all u hu _ mem (fun hv ↦ miss ⟨_,hv,v,rfl,active⟩)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Reading the translated wall in a regular projection -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Replication Subdivision Wall Perimeter Patchwork
open scoped Classical

theorem projection :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Tracks PortCut in
    open Fringe in
    ∀ {F H : Type} [Fintype F] (r x y t : ℕ) (D : Link r → ℕ)
      (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
      (T : Relations.Rel F (Mark D)) (q : F → H),
      Placed x y p l → Faithful T →
        Injective (label D T q x y t l) ∧
        copies (rectangle D T q x y t l) (label D T q x y t l) =
          paths (ZMod 2) (lo (12*t)) (hi (12*t)) (D ∘ l) := by
  intro F H _ r x y t D p l T q place faith
  obtain ⟨inj,_,_,_,eq⟩ := restrict r (12*t) x y D p l place
  constructor
  · intro i j same
    exact inj (Sum.inr.inj (congrArg Subtype.val same))
  have allSteps : copies (wallSpace D T) Sum.inr = paths (ZMod 2) (lo r) (hi r) D :=
    PotentialTable.projection _ _ T faith
  rw [← eq,← allSteps,copies_comp]
  exact copies_comp (wallSpace D T) Subtype.val (label D T q x y t l)

theorem regularOn :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Tracks PortCut in
    open Fringe in
    ∀ {F H : Type} [Fintype F] (r x y t : ℕ) (D : Link r → ℕ)
      (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
      (T : Relations.Rel F (Mark D)) (q : F → H) (X : Set (Site r)),
      Placed x y p l → middleBox r x y t ⊆ X → Set.range p ⊆ X →
      Regular (project (wallSpace D T) (region D T q X)) → Regular (rectangle D T q x y t l) := by
  intro F H _ r x y t D p l T q X place middle sites reg
  have sub : strip D T q x y t l ⊆ region D T q X := by
    rintro _ (⟨i,⟨P,hP,active⟩,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact .inl ⟨i,⟨P,middle hP,active⟩,rfl⟩
    exact .inr ⟨step D l i,sites ⟨_,(place.left i.1).symm⟩,rfl⟩
  let readStrip : ↥(strip D T q x y t l) → ↥(region D T q X) := Set.inclusion sub
  have regular := Replication.regular readStrip reg
  change Regular (copies (copies (wallSpace D T) Subtype.val) readStrip) at regular
  rw [copies_comp] at regular
  exact regular

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A protected regular rectangle in the original labelling -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Replication Perimeter PortCut Patchwork Fringe
open scoped Classical

theorem coverage :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Subdivision Tracks Wall in
    open Brick in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space I) (V Z : Space E) (S B : Set E)
      (e : E ≃ I) (b : ℕ), B ⊆ S → Protected Z S B → distance (copies U e) Z ≤ b →
      project Z S = project V S → Covered U (project V S) (e ∘ Subtype.val) (Subtype.val ⁻¹' B) b := by
  intro E I _ _ U V Z S B e b sub safe dist eq
  rw [← eq]
  refine ⟨e.injective.comp Subtype.val_injective,⟨copies Z e.symm,?_,?_⟩,?_⟩
  · have cost := (distance_map_le (copies U e) Z (read (ZMod 2) e.symm)).trans dist
    change distance (copies (copies U e) e.symm) (copies Z e.symm) ≤ b at cost
    rwa [copies_leftInverse (π := (e : E → I)) (σ := (e.symm : I → E))
      U e.apply_symm_apply] at cost
  · have back := (Minor.refl (U := copies Z e.symm)).has.relabel e
    rw [copies_leftInverse (π := (e.symm : I → E)) (σ := (e : E → I))
      Z e.symm_apply_apply] at back
    exact back.project S
  intro A dis
  exact relabel U Z e _ _ A b dist (protects Z S B sub safe A dis)

theorem useFit :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Subdivision Tracks Wall in
    open Brick in
    ∀ {F H I : Type} [Fintype F] [Fintype H] [Fintype I] (r x y t k b : ℕ)
      (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
      (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r) (X : Set (Site r))
      (U : Space I) (e : F ⊕ Steps D ≃ I),
      k+20 ≤ t → Fit r x y t X p l → Faithful T → EvenMarks T → Supports T q →
      o ∉ X → Patch D T q X o k → distance (copies U e) (wallSpace D T) ≤ b →
      Regular (project (wallSpace D T) (region D T q X)) →
        Covered U (rectangle D T q x y t l) (e ∘ Subtype.val) (edgeFringe D T q x y t l) (b+1) ∧
        Regular (rectangle D T q x y t l) ∧ Injective (label D T q x y t l) ∧
        copies (rectangle D T q x y t l) (label D T q x y t l) =
          paths (ZMod 2) (lo (12*t)) (hi (12*t)) (D ∘ l) := by
  rintro F H I _ _ _ r x y t k b D p l T q o X U e size ⟨pl,middle,sites⟩
    faith even parts out patch dist reg
  have inner : Patch D T q (middleBox r x y t) o k := by
    rintro j ⟨P,hP,active⟩
    exact patch j ⟨P,middle hP,active⟩
  obtain ⟨c,rim⟩ := boundary r x y t k D p l T q o size pl (fun h ↦ out (middle h)) inner
  obtain ⟨Z,_,cost,eq,safe⟩ := oneEdit _ _ T q _ _ _ _ _ c faith even parts rim
  refine ⟨?_,regularOn r x y t D p l T q X pl middle sites reg,
    projection r x y t D p l T q pl faith⟩
  exact coverage U (wallSpace D T) Z (strip D T q x y t l) (Sum.inr '' fringe D t l) e (b+1)
    (Set.Subset.trans (Set.image_mono rim.subset) Set.subset_union_right)
    safe ((distance_triangle _ _ _).trans (Nat.add_le_add dist cost)) eq

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Refining the physical labels to connected summands -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Replication TableRegion PortCut Patchwork Perimeter
open scoped Classical

theorem refineParts :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable Subdivision Tracks Wall in
    open Fringe in
    open Block in
    ∀ {F H V : Type} [Fintype F] (T : Relations.Rel F V) (q : F → H), Supports T q →
      ∃ t : F → F, Clique.Refines t q ∧ Supports T t ∧ Connected T t ∧
        ∀ i v, meets T t (t i) v → meets T q (q i) v := by
  intro F H V _ T q parts
  obtain ⟨t,ind,comp⟩ := Clique.splitComponents (T.map (phys F V))
  have finer : Clique.Refines t q := by
    intro i j same
    let A := t ⁻¹' {t j}
    let B := q ⁻¹' {q j}
    have closed : Clique.ClosedOn (T.map (phys F V)) (A ∩ B) := by
      rintro _ ⟨z,hz,rfl⟩
      have mask : B.indicator (phys F V z) ∈ T.map (phys F V) := parts (q j) z hz
      have eq : (A ∩ B).indicator (phys F V z) = A.indicator (B.indicator (phys F V z)) := by
        funext e
        by_cases he : e ∈ A <;> simp [Set.indicator,he]
      rw [eq]
      exact (comp j).2.1 _ mask
    have eq := (comp j).2.2 _ Set.inter_subset_left ⟨j,rfl,rfl⟩ closed
    exact (eq.symm.subset same).2
  refine ⟨t,finer,?_,comp,?_⟩
  · intro h z hz
    exact ind {h} (phys F V z) ⟨z,hz,rfl⟩
  rintro i v ⟨z,hz,off,live⟩
  exact ⟨z,hz,fun e ne ↦ off e (mt (finer e i) ne),live⟩

private theorem represented {F V : Type} {T : Relations.Rel F V} {t : F → F} {j : F} {v : V}
    (faith : Faithful T) (hit : meets T t j v) : j ∈ Set.range t := by
  obtain ⟨z,hz,off,nz⟩ := hit
  by_contra miss
  have zero : phys F V z = phys F V 0 := funext fun e ↦ off e (fun eq ↦ miss ⟨e,eq⟩)
  exact nz (congrFun (faith hz T.zero_mem zero) _)

theorem refineSquare :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable Subdivision Tracks Wall in
    open Fringe in
    open Block in
    ∀ {F H : Type} [Fintype F] (r : ℕ) (D : Link r → ℕ)
      (T : Relations.Rel F (Mark D)) (q : F → H) (X : Set (Site r)) (o : Site r) (k : ℕ),
      Faithful T → Supports T q → Patch D T q X o k → Regular (project (wallSpace D T) (region D T q X)) →
      ∃ t : F → F, Supports T t ∧ Connected T t ∧ Patch D T t X o k ∧
        Regular (project (wallSpace D T) (region D T t X)) := by
  intro F H _ r D T q X o k faith parts patch reg
  obtain ⟨t,_,support,conn,transfer⟩ := refineParts T q parts
  refine ⟨t,support,conn,?_,?_⟩
  · rintro j ⟨P,hP,v,own,hit⟩
    obtain ⟨i,rfl⟩ := represented faith hit
    rintro A B ⟨a,na,ha,ma⟩ ⟨b,nb,hb,mb⟩
    exact patch (q i) ⟨P,hP,v,own,transfer i v hit⟩ A B
      ⟨a,na,ha,transfer i a ma⟩ ⟨b,nb,hb,transfer i b mb⟩
  have sub : region D T t X ⊆ region D T q X := by
    rintro _ (⟨i,⟨P,hP,v,own,hit⟩,rfl⟩ | he)
    · exact .inl ⟨i,⟨P,hP,v,own,transfer i v hit⟩,rfl⟩
    exact .inr he
  have inherited := Replication.regular (Set.inclusion sub) reg
  change Regular (copies (copies (wallSpace D T) Subtype.val) (Set.inclusion sub)) at inherited
  rw [copies_comp] at inherited
  exact inherited

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Obtaining a regular panel with a controlled fringe -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Saturation PortCut Tracks

theorem exactSteps :
    open Finset Matrix Module Binary Function Cap in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision Wall Perimeter in
    open Patchwork Fringe in
    ∀ a m t (P : Panel a m t), Injective P.steps ∧
      copies P.R P.steps = paths (ZMod 2) (lo (12*t)) (hi (12*t)) P.lengths := by
  intro a m t P
  exact projection P.r P.x P.y t P.D P.p P.l P.T P.q P.shift P.faithful

theorem build :
    open Finset Matrix Module Binary Function Cap in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision Wall Perimeter in
    open Patchwork Fringe in
    ∀ {I : Type} [Fintype I] (L : Submodule ℚ (I → ℚ)) (r a b c : ℕ) (s : ℕ → ℕ),
      1 ≤ c → (∀ m, a+20 ≤ s m) → c * required s ≤ r →
      RationalWall.Given L r a b c →
      ∃ m ≤ Level s, ∃ (P : Panel a m (s m)) (i : P.Labels → I), Brick.Covered (modTwo L) P.R i P.B (b+1) := by
  intro I _ L r a b c s hc high large given
  obtain ⟨D,_,F,inst,e,_,located⟩ := given
  obtain ⟨H,_,T,q,_,o,k,i,j,n,hk,_,dist,long,good,both⟩ := located
  obtain ⟨faith,even,locality,remote,_,room,window,_,patch⟩ := good
  have outside : o ∉ square r i j n := fun h ↦ remote.2.2 (window h)
  obtain ⟨t,parts,connected,patch',reg⟩ := refineSquare r D T q _ o k
    faith locality.1 patch both.1
  have enough : required s ≤ n := Nat.le_of_mul_le_mul_left (large.trans long) hc
  obtain ⟨m,small,x,y,p,l,fit,mode⟩ := chooseScale r i j n s (oddSites D T t o) room enough
  have widened : Patch D T t (square r i j n) o a := by
    intro u active P Q hp hq
    have near := patch' u active P Q hp hq
    unfold far within close at near ⊢
    omega
  obtain ⟨cover,regular,_⟩ := useFit r x y (s m) a b D p l T t o _ (modTwo L) e
    (high m) fit faith even parts outside widened dist reg
  let P : Panel a m (s m) := {
    F := F
    finite := inst
    r := r
    x := x
    y := y
    D := D
    T := T
    q := t
    o := o
    p := p
    l := l
    high := high m
    shift := fit.1
    remote := fun h ↦ outside (fit.2.2 h)
    outside := fun h ↦ outside (fit.2.1 h)
    faithful := faith
    even := even
    parts := parts
    connected := connected
    patch := by
      rintro u ⟨P,hP,active⟩
      exact widened u ⟨P,fit.2.1 hP,active⟩
    mode := mode
    regular := regular }
  exact ⟨m,small,P,e ∘ Subtype.val,cover⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Sites occupied by a single physical or step label -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall Subdivision
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t}

private theorem group_single (e : P.Labels) (j : Link (12*t)) :
    j ∈ P.groups {e} ↔ ∃ i : Steps P.lengths, i.1 = j ∧ P.steps i = e := by
  constructor
  · rintro ⟨x,⟨i,hi,rfl⟩,hx⟩
    exact ⟨i,hi,hx⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,⟨i,hi,rfl⟩,rfl⟩

private theorem phys_single (e : P.Labels) (i : P.F) :
    i ∈ P.physical {e} ↔ e.val = .inl i := by
  simp [Panel.physical,eq_comm]

theorem stepSites :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t), ∀ e : Steps P.lengths,
      P.loc (P.steps e) = {P.p (lo _ e.1),P.p (hi _ e.1)} := by
  intro a m t P e
  have groups : P.groups {P.steps e} = {e.1} := by
    ext j
    rw [group_single]
    constructor
    · rintro ⟨i,hi,eq⟩
      obtain rfl := (exactSteps a m t P).1 eq
      exact hi.symm
    intro hj
    exact ⟨e,(show j = e.1 from hj).symm,rfl⟩
  have none : P.points {P.steps e} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨i,hi,_⟩
    exact Sum.inr_ne_inl ((phys_single _ _).mp hi)
  simp [Panel.loc,Panel.sites,Panel.blocked,exceptions,groups,none]
  exact Set.pair_comm _ _

theorem physicalSites :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (e : P.Labels) (i : P.F),
      e.val = Sum.inl i →
      P.loc e = {u | ∃ v, v ≠ .inl P.o ∧ P.own v = u ∧ meets P.T P.q (P.q i) v} := by
  intro a m t P e i eq
  have groups : P.groups {e} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := (group_single e j).mp hj
    exact Sum.inr_ne_inl eq
  simp only [Panel.loc,Panel.sites,Panel.blocked,exceptions,groups,Set.image_empty,
    Set.union_empty]
  ext u
  simp [Panel.points,phys_single,eq]

private theorem physical_located (e : P.Labels) (i : P.F) (eq : e.val = .inl i) :
    (P.loc e).Nonempty ∧ P.loc e ⊆ Set.range P.p ∧
    ∀ v ∈ P.loc e, ∀ w ∈ P.loc e, far (a+1) v w := by
  have used := physical_used ((phys_single e i).mpr eq)
  have localize := locality a m t P _ used
  rw [physicalSites a m t P e i eq]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,hu,v,own,hit⟩ := used
    refine ⟨u,v,?_,own,hit⟩
    rintro rfl
    exact P.outside ((show P.o = u from own).symm ▸ hu)
  · rintro _ ⟨v,ne,rfl,hit⟩
    obtain ⟨w,rfl⟩ := (localize v ne hit).1
    exact ⟨_,(P.shift.owner_node P.D w).symm⟩
  rintro _ ⟨v,nv,rfl,hv⟩ _ ⟨w,nw,rfl,hw⟩
  have near := (localize v nv hv).2 w nw hw
  unfold far within close at near ⊢
  omega

theorem located :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t), ∀ e, (P.loc e).Nonempty ∧ P.loc e ⊆ Set.range P.p ∧
      ∀ v ∈ P.loc e, ∀ w ∈ P.loc e, far (a+1) v w := by
  intro a m t P e
  rcases e.property with ⟨i,_,eq⟩|⟨_,⟨k,rfl⟩,eq⟩
  · exact physical_located e i eq.symm
  change Steps P.lengths at k
  have same : P.steps k = e := Subtype.ext eq
  rw [← same,stepSites a m t P k]
  refine ⟨⟨_,Set.mem_insert ..⟩,?_,?_⟩
  · rintro _ (rfl|h)
    · exact Set.mem_range_self _
    exact ⟨_,(Set.mem_singleton_iff.mp h).symm⟩
  have near := (wallSteps _ _ _).mp ⟨k.1,rfl,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro _ (rfl|rfl) _ (rfl|rfl) <;>
    simp only [far,within,close,P.shift.column,P.shift.level] <;> omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Constant potentials on the entire subdivided annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Relations Subdivision Tracks Wall PortCut

variable {a m t u : ℕ} {P : Panel a m t} {c : Site P.r} {S T : Set P.Labels}

private theorem retained (deep : P.deep c (8*u)) {i : Link P.r}
    (low : lo P.r i ∈ ring c (2*u) (6*u)) : i ∈ Set.range P.l := by
  have pos : u ≠ 0 := by
    rintro rfl
    exact low.2 low.1
  have sub (v : Site P.r) (near : far (8*u) c v) : v ∈ Set.range P.p := by
    have hit := deep.2 v near
    have size := P.high
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq] at hit
    apply (fill _ _ _ _ P.p P.l P.shift).1 <;> omega
  have edge := (wallSteps P.r _ _).mp ⟨i,rfl,rfl⟩
  have near := low.1
  unfold far within close at near
  apply (fill _ _ _ _ P.p P.l P.shift).2
  · apply sub
    unfold far within close
    omega
  apply sub
  unfold far within close
  omega

private theorem absent (gap : P.gap c u S T) (e : Steps P.lengths)
    (low : lo P.r (P.l e.1) ∈ ring c (2*u) (6*u)) : P.steps e ∉ S ∪ T := by
  have loc : lo P.r (P.l e.1) ∈ P.loc (P.steps e) := by
    rw [stepSites,P.shift.left]
    exact Set.mem_insert ..
  have hit (A : Set P.Labels) (h : P.steps e ∈ A) : lo P.r (P.l e.1) ∈ P.sites A := by
    rw [sites]
    exact Set.mem_iUnion₂.mpr ⟨_,h,loc⟩
  rintro (h|h)
  · have near := gap.1 _ (hit S h)
    apply low.2
    unfold far within close at near ⊢
    omega
  have near := low.1
  apply gap.2 _ (hit T h)
  unfold far within close at near ⊢
  omega

theorem constant_of_belt (tie : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe Block in
    ∀ r u (c : Site r), 10 ≤ u → depth c (8*u) →
      ∀ w : Bits (Site r),
      (∀ i, lo r i ∈ ring c (2*u) (6*u) → hi r i ∈ ring c (2*u) (6*u) →
        w (lo r i) = w (hi r i)) →
      ∃ b, ∀ v ∈ ring c (2*u) (6*u), w v = b)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
      ∀ x : Bits (P.F ⊕ Mark P.D), (∀ e ∉ S ∪ T, P.output x e = 0) →
        ∃ b, ∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b := by
  intro a m t P c u S T size deep gap x hx
  let w := marks P.F (Tracks.Mark P.D) x
  have flat (i : Link P.r) (low : lo P.r i ∈ ring c (2*u) (6*u))
      (j : Fin (P.D i + 1)) :
      diff (ZMod 2) (source (lo P.r) P.D) (target (hi P.r) P.D) w ⟨i,j⟩ = 0 := by
    obtain ⟨k,rfl⟩ := retained deep low
    exact hx _ (absent gap ⟨k,j⟩ low)
  have ends (i : Link P.r) (low : lo P.r i ∈ ring c (2*u) (6*u)) :
      w (.inl (lo P.r i)) = w (.inl (hi P.r i)) := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← pathSum (lo P.r) (hi P.r) P.D w i]
    exact Finset.sum_eq_zero fun j _ ↦ flat i low j
  obtain ⟨b,same⟩ := tie P.r u c (by omega) deep.1 (w ∘ Sum.inl) (fun i low _ ↦ ends i low)
  refine ⟨b,fun v near ↦ ?_⟩
  have wide : P.own v ∈ ring c (2*u) (6*u) := by
    simp only [ring,Set.mem_ofPred_eq,far,within,close] at near ⊢
    omega
  rcases v with v|⟨i,j⟩
  · exact same v wide
  have follow (k : Fin (P.D i + 1)) : w (source (lo P.r) P.D ⟨i,k⟩) = b := by
    induction k using Fin.induction with
    | zero => exact same _ wide
    | succ k ih =>
      have eq : w (target (hi P.r) P.D ⟨i,k.castSucc⟩) =
          w (source (lo P.r) P.D ⟨i,k.castSucc⟩) := sub_eq_zero.mp (flat i wide k.castSucc)
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using eq.trans ih
  exact follow j.succ

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Finding an empty annulus and partitioning the labels across it -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks

theorem hole :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ r (c : Site r) (d n : ℕ) (A : Set (Site r)), A.ncard ≤ n →
      ∃ u, d ≤ u ∧ 8*u ≤ d * 8^(n+1) ∧ Disjoint A (ring c u (8*u)) := by
  intro r c d n A few
  let radius (j : ℕ) := d * 8^j
  have mono : Monotone radius :=
    fun _ _ le ↦ Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) le)
  have next (j) : 8 * radius j = radius (j+1) := by
    unfold radius
    rw [Nat.mul_comm 8,pow_succ,Nat.mul_assoc]
  by_contra no
  have hit (j : Fin (n+1)) : ∃ v : A, v.val ∈ ring c (radius j) (8 * radius j) := by
    have lower : d ≤ radius j := by
      have h := mono (Nat.zero_le j.val)
      simpa [radius] using h
    have upper : 8 * radius j ≤ radius (n+1) := (next _).trans_le (mono j.isLt)
    have bad : ¬ Disjoint A (ring c (radius j) (8 * radius j)) :=
      fun dis ↦ no ⟨_,lower,upper,dis⟩
    obtain ⟨v,hv,near⟩ := Set.not_disjoint_iff.mp bad
    exact ⟨⟨v,hv⟩,near⟩
  choose p mem using hit
  have sep (i j : Fin (n+1)) (lt : i < j) : p i ≠ p j := by
    intro eq
    have le : 8 * radius i ≤ radius j := (next _).trans_le (mono lt)
    have near := (mem i).1
    rw [eq] at near
    apply (mem j).2
    unfold far within close at near ⊢
    omega
  have inj : Function.Injective p := by
    intro i j eq
    exact le_antisymm (le_of_not_gt (fun h ↦ sep _ _ h eq.symm))
      (le_of_not_gt (fun h ↦ sep _ _ h eq))
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at bound
  omega

theorem partition :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (A : Set P.Labels),
      a+1 ≤ u → Disjoint (P.sites A) (ring c u (8*u)) →
        ∃ S T, S ∪ T = A ∧ P.gap c u S T := by
  intro a m t P c u A size empty
  let S := {e ∈ A | ∃ v ∈ P.loc e, far u c v}
  have closeIn (e : P.Labels) (he : e ∈ A) (v) (hv : v ∈ P.loc e)
      (near : far (8*u) c v) : far u c v := by
    have mem : v ∈ P.sites A := by
      rw [sites]
      exact Set.mem_iUnion₂.mpr ⟨e,he,hv⟩
    exact Classical.byContradiction fun bad ↦ Set.disjoint_left.mp empty mem ⟨near,bad⟩
  refine ⟨S,A \ S,Set.union_sdiff_cancel (show S ⊆ A from fun _ h ↦ h.1),?_,?_⟩
  · intro v hv
    rw [sites] at hv
    obtain ⟨e,⟨he,w,hw,near⟩,loc⟩ := Set.mem_iUnion₂.mp hv
    apply closeIn e he v loc
    have distance := (located a m t P e).2.2 w hw v loc
    unfold far within close at near distance ⊢
    omega
  intro v hv near
  rw [sites] at hv
  obtain ⟨e,⟨he,out⟩,loc⟩ := Set.mem_iUnion₂.mp hv
  exact out ⟨he,v,loc,closeIn e he v loc near⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Recovering the potentials and physical coordinates of panel words -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Subdivision Tracks Wall PotentialTable Patchwork
open scoped Classical

theorem grounded :
    open Finset Matrix Module Function Cap Saturation in
    open Replication TableRegion PortCut Perimeter in
    open Fringe Block in
    ∀ a m t (P : Panel a m t), P.solutions.map P.output = P.R ∧ (dual P.T).map P.output = P.R := by
  intro a m t P
  have full : (dual P.T).map P.output = P.R := by
    rw [Panel.output,Submodule.map_comp]
    rfl
  refine ⟨le_antisymm ((Submodule.map_mono (show P.solutions ≤ dual P.T from inf_le_left)).trans
    full.le) ?_,full⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,zero,sol,eq⟩ := ground P.T (source (lo P.r) P.D) (target (hi P.r) P.D)
    (.inl P.o) P.even x hx
  let y := Sum.elim (phys P.F (Steps P.D) x) u
  have emit_eq : emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D) y = x := by
    funext i
    cases i with
    | inl => rfl
    | inr e => exact congrFun eq e
  refine ⟨y,⟨sol,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext i
    obtain ⟨i,hi⟩ := i
    obtain rfl := Set.mem_singleton_iff.mp hi
    exact zero
  exact congrArg (restrictCoords (ZMod 2) P.labels) emit_eq

theorem stepValues :
    open Finset Matrix Module Function Cap Saturation in
    open Replication TableRegion PortCut Perimeter in
    open Fringe Block in
    ∀ a m t (P : Panel a m t), ∀ x : Bits (P.F ⊕ Mark P.D),
      P.output x ∘ P.steps =
        diff (ZMod 2) (source (lo (12*t)) P.lengths)
          (target (hi (12*t)) P.lengths) (P.potential x) := by
  intro a m t P x
  obtain ⟨_,_,left,right,_⟩ := restrict P.r (12*t) P.x P.y P.D P.p P.l P.shift
  funext e
  change x (.inr (target (hi P.r) P.D (step P.D P.l e))) -
    x (.inr (source (lo P.r) P.D (step P.D P.l e))) = _
  exact congrArg₂ (fun i j ↦ x (.inr i) - x (.inr j)) (right e) (left e)

private theorem embed_mask {E : Type} (D : Set E) (S : Set D) (x : Bits E) :
    PartialDevice.embed D (S.indicator (restrictCoords (ZMod 2) D x)) =
      (Subtype.val '' S).indicator x := by
  funext i
  by_cases hi : i ∈ D
  · have mem : i ∈ Subtype.val '' S ↔ (⟨i,hi⟩ : D) ∈ S := by
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact hj
      exact fun h ↦ ⟨_,h,rfl⟩
    simp [PartialDevice.embed,Set.indicator,restrictCoords,hi,mem]
  have out : i ∉ Subtype.val '' S := by
    rintro ⟨j,_,rfl⟩
    exact hi j.property
  simp [PartialDevice.embed,Set.indicator,hi,out]

theorem physicalValues :
    open Finset Matrix Module Function Cap Saturation in
    open Replication TableRegion PortCut Perimeter in
    open Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels)
      (x : Bits (P.F ⊕ Mark P.D)),
      P.coordinates (S.indicator (P.output x)) =
        (P.physical S).indicator (phys P.F (Mark P.D) x) := by
  intro a m t P S x
  funext i
  exact congrFun (embed_mask P.labels S
    (emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D) x)) (.inl i)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Separating panel outputs with disjoint sets of sites -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Subdivision Tracks Wall PotentialTable Patchwork TableRegion
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {S T : Set P.Labels}

private theorem factor_here {h : P.F} (hh : h ∈ P.q '' P.physical S)
    {v : Tracks.Mark P.D} (ne : v ≠ .inl P.o) (hit : meets P.T P.q h v) :
    P.own v ∈ P.sites S := by
  obtain ⟨i,hi,rfl⟩ := hh
  exact .inl (.inl ⟨i,hi,v,ne,rfl,hit⟩)

private theorem disjoint_parts (dis : Disjoint (P.sites S) (P.sites T)) :
    Disjoint (P.q '' P.physical S) (P.q '' P.physical T) := by
  apply Set.disjoint_left.mpr
  rintro h ⟨i,hi,rfl⟩ ht
  obtain ⟨u,hu,v,own,hit⟩ := physical_used hi
  have ne : v ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = u from own).symm ▸ hu)
  exact Set.disjoint_left.mp dis (factor_here (h := P.q i) ⟨i,hi,rfl⟩ ne hit)
    (factor_here ht ne hit)

theorem ends_here {k : Steps P.lengths} (hk : P.steps k ∈ S) :
    P.own (P.mapNode (source (lo (12*t)) P.lengths k)) ∈ P.sites S ∧
    P.own (P.mapNode (target (hi (12*t)) P.lengths k)) ∈ P.sites S := by
  have loc : P.loc (P.steps k) ⊆ P.sites S := by
    rw [sites a m t P S]
    exact fun _ h ↦ Set.mem_iUnion₂.mpr ⟨_,hk,h⟩
  rw [stepSites a m t P k] at loc
  have low : P.p (lo _ k.1) ∈ P.sites S := loc (Set.mem_insert ..)
  have high : P.p (hi _ k.1) ∈ P.sites S := loc (Set.mem_insert_of_mem _ rfl)
  unfold Panel.own Panel.mapNode
  erw [P.shift.owner_node,P.shift.owner_node]
  constructor
  · unfold source
    cases k.2 using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ] <;> exact low
  unfold target
  cases k.2 using Fin.lastCases <;> simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
  · exact high
  exact low

theorem output_eq {x y : Bits (P.F ⊕ Tracks.Mark P.D)}
    (physEq : ∀ i ∈ P.physical S, y (.inl i) = x (.inl i))
    (markEq : ∀ v, P.own v ∈ P.sites S → y (.inr v) = x (.inr v)) :
    ∀ e ∈ S, P.output y e = P.output x e := by
  intro e he
  rcases e.property with ⟨i,_,eq⟩|⟨_,⟨k,rfl⟩,eq⟩
  · let f := emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D)
    change f y e.val = f x e.val
    rw [← eq]
    exact physEq i ⟨e,he,eq.symm⟩
  change Steps P.lengths at k
  have same : P.steps k = e := Subtype.ext eq
  rw [← same] at he ⊢
  obtain ⟨low,high⟩ := ends_here he
  refine (congrFun (stepValues a m t P y) k).trans
    (Eq.trans ?_ (congrFun (stepValues a m t P x) k).symm)
  exact congrArg₂ (fun a b : ZMod 2 ↦ a-b) (markEq _ high) (markEq _ low)

theorem primal :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PortCut Perimeter in
    open Fringe Block in
    ∀ a m t (P : Panel a m t) (S T : Set P.Labels), Disjoint (P.sites S) (P.sites T) →
      Apart P.R S T := by
  intro a m t P S T dis x hx
  rw [← (grounded a m t P).1] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have zero : y (.inr (.inl P.o)) = 0 := (Wing.mem_center_iff.mp hy).2 _ rfl
  let u := (P.own ⁻¹' P.sites S).indicator (marks P.F (Tracks.Mark P.D) y)
  have sameM (v) (hv : P.own v ∈ P.sites S) : u v = y (.inr v) :=
    Set.indicator_of_mem (show v ∈ P.own ⁻¹' P.sites S from hv) _
  have offM (v) (hv : P.own v ∈ P.sites T) : u v = 0 :=
    Set.indicator_of_notMem (show v ∉ P.own ⁻¹' P.sites S from Set.disjoint_right.mp dis hv) _
  have groundU : u (.inl P.o) = 0 := by
    simp [u,Set.indicator,show marks P.F (Tracks.Mark P.D) y (.inl P.o) = 0 from zero]
  have full : u ∈ (dual P.T).map (marks P.F (Tracks.Mark P.D)) := by
    rw [(faithful_iff_full P.T).mp P.faithful]
    exact Submodule.mem_top
  obtain ⟨z,hz,read⟩ := full
  let M := P.q '' P.physical S
  let N := P.q '' P.physical T
  let w : Bits P.F := fun i ↦ if P.q i ∈ M then y (.inl i) else
    if P.q i ∈ N then 0 else z (.inl i)
  have same (i) (hi : P.q i ∈ M) : w i = y (.inl i) := by simp [w,hi]
  have off (i) (hi : P.q i ∈ N) : w i = 0 := by
    have out : P.q i ∉ M := Set.disjoint_right.mp (disjoint_parts dis) hi
    simp only [w,ite_eq_right out,ite_eq_left hi]
  have valid : Sum.elim w u ∈ dual P.T := by
    apply paste P.T P.q P.faithful P.parts
    intro h
    by_cases sel : h ∈ M
    · refine ⟨y,hy.1,fun i eq ↦ (same i (eq.symm ▸ sel)).symm,?_⟩
      intro v hit
      by_cases ne : v = .inl P.o
      · subst v; exact zero.trans groundU.symm
      exact (sameM v (factor_here sel ne hit)).symm
    by_cases tag : h ∈ N
    · refine ⟨0,(dual P.T).zero_mem,fun i eq ↦ (off i (eq.symm ▸ tag)).symm,?_⟩
      intro v hit
      by_cases ne : v = .inl P.o
      · subst v; exact groundU.symm
      exact (offM v (factor_here tag ne hit)).symm
    exact ⟨z,hz,fun i eq ↦ by simp only [w,eq,ite_eq_right sel,ite_eq_right tag],
      fun v _ ↦ congrFun read v⟩
  refine ⟨P.output (Sum.elim w u),?_,?_,?_⟩
  · rw [← (grounded a m t P).2]
    exact ⟨_,valid,rfl⟩
  · exact output_eq (fun i hi ↦ same i ⟨i,hi,rfl⟩) sameM
  simpa only [map_zero,Pi.zero_apply] using
    (output_eq (P := P) (S := T) (x := 0) (y := Sum.elim w u)
      (fun i hi ↦ off i ⟨i,hi,rfl⟩) offM)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Cutting a panel word across a constant annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Subdivision Tracks Wall PotentialTable Patchwork TableRegion
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {S : Set P.Labels}

private theorem translate {x : Bits (P.F ⊕ Tracks.Mark P.D)} (hx : x ∈ dual P.T)
    (b : ZMod 2) : ∃ y ∈ dual P.T, P.output y = P.output x ∧
      ∀ v, y (.inr v) = x (.inr v) - b := by
  let p := marks P.F (Tracks.Mark P.D) x
  let w := phys P.F (Tracks.Mark P.D) x
  let k : Bits (Tracks.Mark P.D) := fun _ ↦ b
  refine ⟨Sum.elim w (p-k),?_,?_,fun v ↦ rfl⟩
  · have orig : Sum.elim w p ∈ dual P.T := by
      rwa [show Sum.elim w p = x by funext i; cases i <;> rfl]
    apply elim_dual.mpr
    intro d hd
    have zero : marks P.F (Tracks.Mark P.D) d ⬝ᵥ k = 0 := by
      change ∑ v, d (.inr v) * b = 0
      rw [← Finset.sum_mul,P.even d hd,zero_mul]
    rw [dotProduct_sub,zero,sub_zero]
    exact elim_dual.mp orig d hd
  apply congrArg (restrictCoords (ZMod 2) P.labels)
  funext i
  rcases i with i|i
  · rfl
  change p (target (hi P.r) P.D i) - b - (p (source (lo P.r) P.D i) - b) =
    p (target (hi P.r) P.D i) - p (source (lo P.r) P.D i)
  abel

private theorem common_part {T : Set P.Labels}
    (uniform : ∀ e d : P.Labels, P.loc e = P.loc d → e ∈ S → d ∉ T) :
    Disjoint (P.q '' P.physical S) (P.q '' P.physical T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,⟨e,he,eq⟩,rfl⟩ ⟨j,⟨d,hd,eq'⟩,same⟩
  apply uniform e d _ he hd
  rw [physicalSites a m t P e i eq,physicalSites a m t P d j eq',same]

private theorem contact {h : P.F} (hh : h ∈ P.q '' P.physical S)
    {v : Tracks.Mark P.D} (hit : meets P.T P.q h v) :
    P.own v ∈ P.sites S ∨ (v = .inl P.o ∧ h ∈ P.partsUsed) := by
  obtain ⟨i,hi,rfl⟩ := hh
  by_cases ne : v = .inl P.o
  · exact .inr ⟨ne,physical_used hi⟩
  exact .inl (.inl (.inl ⟨i,hi,v,ne,rfl,hit⟩))

/-- Keep the selected physical factors and their potentials. At sites occupied
by both sets of labels the two prescriptions agree since the potential is zero. -/
private theorem mask_output {y : Bits (P.F ⊕ Tracks.Mark P.D)} (hy : y ∈ dual P.T)
    (dis : Disjoint (P.q '' P.physical S) (P.q '' P.physical Sᶜ))
    (u : Bits (Tracks.Mark P.D))
    (sameM : ∀ v, P.own v ∈ P.sites S → u v = y (.inr v))
    (offM : ∀ v, P.own v ∈ P.sites Sᶜ → u v = 0)
    (root : ∀ h ∈ P.partsUsed, meets P.T P.q h (.inl P.o) →
      y (.inr (.inl P.o)) = 0 ∧ u (.inl P.o) = 0) :
    S.indicator (P.output y) ∈ P.R := by
  have full : u ∈ (dual P.T).map (marks P.F (Tracks.Mark P.D)) := by
    rw [(faithful_iff_full P.T).mp P.faithful]
    exact Submodule.mem_top
  obtain ⟨z,hz,read⟩ := full
  let M := P.q '' P.physical S
  let N := P.q '' P.physical Sᶜ
  let w : Bits P.F := fun i ↦ if P.q i ∈ M then y (.inl i) else
    if P.q i ∈ N then 0 else z (.inl i)
  have same (i) (hi : P.q i ∈ M) : w i = y (.inl i) := by simp [w,hi]
  have off (i) (hi : P.q i ∈ N) : w i = 0 := by
    have out : P.q i ∉ M := Set.disjoint_right.mp dis hi
    simp only [w,ite_eq_right out,ite_eq_left hi]
  have valid : Sum.elim w u ∈ dual P.T := by
    apply paste P.T P.q P.faithful P.parts
    intro h
    by_cases sel : h ∈ M
    · refine ⟨y,hy,fun i eq ↦ (same i (eq.symm ▸ sel)).symm,?_⟩
      intro v hit
      rcases contact sel hit with hv|⟨rfl,used⟩
      · exact (sameM v hv).symm
      exact (root h used hit).1.trans (root h used hit).2.symm
    by_cases tag : h ∈ N
    · refine ⟨0,(dual P.T).zero_mem,fun i eq ↦ (off i (eq.symm ▸ tag)).symm,?_⟩
      intro v hit
      rcases contact tag hit with hv|⟨rfl,used⟩
      · exact (offM v hv).symm
      exact (root h used hit).2.symm
    exact ⟨z,hz,fun i eq ↦ by simp only [w,eq,ite_eq_right sel,ite_eq_right tag],
      fun v _ ↦ congrFun read v⟩
  rw [← (grounded a m t P).2]
  refine ⟨_,valid,?_⟩
  funext e
  by_cases he : e ∈ S
  · rw [Set.indicator_of_mem he]
    exact output_eq (fun i hi ↦ same i ⟨i,hi,rfl⟩) sameM e he
  rw [Set.indicator_of_notMem he]
  simpa only [map_zero,Pi.zero_apply] using
    (output_eq (P := P) (S := Sᶜ) (x := 0) (y := Sum.elim w u)
      (fun i hi ↦ off i ⟨i,hi,rfl⟩) offM e he)

theorem slice :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PortCut Perimeter in
    open Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
      ∀ x ∈ P.solutions, (∀ e ∉ S ∪ T, P.output x e = 0) →
        ∀ b, (∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b) → P.allowed b →
          S.indicator (P.output x) ∈ P.R := by
  intro a m t P c u S T size _ gap x hx support b constant allowed
  let N : Set P.Labels := {e | ∃ v ∈ P.loc e, far (4*u) c v}
  have dis : Disjoint (P.q '' P.physical N) (P.q '' P.physical Nᶜ) := by
    apply common_part
    intro e d eq he
    change ∃ v ∈ P.loc e, far (4*u) c v at he
    rw [eq] at he
    exact fun h ↦ h he
  have sub : S ⊆ N := by
    intro e he
    obtain ⟨v,hv⟩ := (located a m t P e).1
    refine ⟨v,hv,?_⟩
    have near := gap.1 v (by rw [sites a m t P S]; exact Set.mem_iUnion₂.mpr ⟨e,he,hv⟩)
    unfold far within close at near ⊢
    omega
  have out : Disjoint N T := by
    apply Set.disjoint_left.mpr
    rintro e ⟨v,hv,near⟩ he
    apply gap.2 v (by rw [sites a m t P T]; exact Set.mem_iUnion₂.mpr ⟨e,he,hv⟩)
    unfold far within close at near ⊢
    omega
  obtain ⟨y,hy,eq,shift⟩ := translate (P := P) hx.1 b
  have replace : S.indicator (P.output x) = N.indicator (P.output y) := by
    rw [eq]
    funext e
    by_cases he : e ∈ S
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem (sub he)]
    rw [Set.indicator_of_notMem he]
    by_cases hn : e ∈ N
    · rw [Set.indicator_of_mem hn]
      exact (support e (fun hit ↦ hit.elim he (Set.disjoint_left.mp out hn))).symm
    rw [Set.indicator_of_notMem hn]
  rw [replace]
  let w : Bits (Tracks.Mark P.D) := fun v ↦ if far (4*u) c (P.own v) then y (.inr v) else 0
  apply mask_output hy dis w
  · intro v hv
    by_cases inner : far (4*u) c (P.own v)
    · exact ite_eq_left inner
    rw [show w v = 0 from ite_eq_right inner,shift]
    rw [sites a m t P N] at hv
    obtain ⟨e,⟨d,hd,near⟩,here⟩ := Set.mem_iUnion₂.mp hv
    have short := (located a m t P e).2.2 d hd _ here
    have ann : P.own v ∈ ring c (3*u) (5*u) := by
      change far (5*u) c (P.own v) ∧ ¬ far (3*u) c (P.own v)
      unfold far within close at short near inner ⊢
      omega
    rw [constant v ann,sub_self]
  · intro v hv
    rw [sites a m t P Nᶜ] at hv
    obtain ⟨e,he,here⟩ := Set.mem_iUnion₂.mp hv
    exact ite_eq_right (fun h ↦ he ⟨_,here,h⟩)
  intro h used hit
  have zero : x (.inr (.inl P.o)) = 0 := (Wing.mem_center_iff.mp hx).2 _ rfl
  have fixed : y (.inr (.inl P.o)) = 0 := by rw [shift,zero,allowed h used hit,sub_zero]
  exact ⟨fixed,by simp [w,fixed]⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Detecting a shore on a connected physical summand -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations PotentialTable TableRegion Block
open scoped Classical

variable {F V : Type} [Fintype F] [Fintype V]

private theorem detect {A : Space F} {x : Bits F} (bad : x ∉ A) :
    ∃ w ∈ dual A, x ⬝ᵥ w = 1 := by
  have h : x ∉ dual (dual A) := by rwa [dual_dual]
  rw [mem_dual] at h
  push Not at h
  obtain ⟨w,hw,nz⟩ := h
  exact ⟨w,hw,(dotProduct_comm x w).trans
    ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz)⟩

theorem factor :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe in
    ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (q : F → F)
      (S : Set F) (e : F) (v : V), Faithful T → Supports T q → Connected T q →
      e ∈ S → meets T q (q e) v →
        ∃ z ∈ T, Local q (q e) z ∧ ∃ x ∈ dual T, (∀ w, w ≠ v → x (.inr w) = 0) ∧
          phys F V z ⬝ᵥ S.indicator (phys F V x) = 1 := by
  intro F V _ _ T q S e v faith parts conn he hit
  let A := fiber q (q e)
  by_cases whole : A ⊆ S
  · obtain ⟨z,hz,localZ,nz⟩ := hit
    have full : Pi.single v 1 ∈ (dual T).map (marks F V) := by
      rw [(faithful_iff_full T).mp faith]
      exact Submodule.mem_top
    obtain ⟨x,hx,val⟩ := full
    refine ⟨z,hz,localZ,x,hx,?_,?_⟩
    · intro w ne
      exact (congrFun val w).trans (Pi.single_eq_of_ne ne _)
    have mask : S.indicator (phys F V z) = phys F V z := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_mem hi _
      exact (Set.indicator_of_notMem hi _).trans (localZ i (fun h ↦ hi (whole h))).symm
    have duality : Sum.elim (phys F V x) (marks F V x) ∈ dual T := by
      rwa [show Sum.elim (phys F V x) (marks F V x) = x by ext (i|i) <;> rfl]
    rw [Device.Words.dot,mask,elim_dual.mp duality z hz,val,dotProduct_single,mul_one]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have split : ¬ Clique.ClosedOn (T.map (phys F V)) (A ∩ S) := by
    intro closed
    have eq := (conn e).2.2 _ Set.inter_subset_left ⟨e,rfl,he⟩ closed
    exact whole (eq.symm.subset.trans Set.inter_subset_right)
  unfold Clique.ClosedOn at split
  push Not at split
  obtain ⟨_,⟨u,hu,rfl⟩,bad⟩ := split
  obtain ⟨z,hz,eq⟩ := parts (q e) u hu
  change phys F V z = A.indicator (phys F V u) at eq
  have localZ : Local q (q e) z :=
    fun i ne ↦ (congrFun eq i).trans (Set.indicator_of_notMem (show i ∉ A from ne) _)
  have mask : S.indicator (phys F V z) = (A ∩ S).indicator (phys F V u) := by
    rw [eq]
    funext i
    by_cases hi : i ∈ S <;> simp [Set.indicator,hi]
  obtain ⟨w,hw,test⟩ := detect bad
  have mem : Sum.elim w (0 : Bits V) ∈ dual T := by
    apply elim_dual.mpr
    intro y hy
    rw [dotProduct_zero]
    exact mem_dual.mp hw _ ⟨y,hy,rfl⟩
  refine ⟨z,hz,localZ,_,mem,fun _ _ ↦ rfl,?_⟩
  rw [Device.Words.dot,mask]
  exact test

theorem isolate :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe in
    ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (q : F → F)
      (h : F) (v : V) (x : Bits (F ⊕ V)), Faithful T → Supports T q →
      x ∈ dual T → (∀ w, w ≠ v → x (.inr w) = 0) →
        ∃ y ∈ dual T, (∀ i, q i = h → y (.inl i) = x (.inl i)) ∧
          ∀ i, q i ≠ h → ¬ meets T q (q i) v → y (.inl i) = 0 := by
  intro F V _ _ T q h v x faith parts hx off
  let w : Bits F := fun i ↦ if q i = h ∨ meets T q (q i) v then x (.inl i) else 0
  refine ⟨Sum.elim w (marks F V x),Patchwork.paste T q faith parts w _ ?_,?_,?_⟩
  · intro j
    by_cases use : j = h ∨ meets T q j v
    · exact ⟨x,hx,fun i hi ↦ by simp [w,hi,use],fun _ _ ↦ rfl⟩
    refine ⟨0,(dual T).zero_mem,fun i hi ↦ by simp [w,hi,use],?_⟩
    intro a hit
    exact (off a (fun eq ↦ use (.inr (eq ▸ hit)))).symm
  · intro i hi
    change w i = _
    simp [w,hi]
  intro i ne miss
  change w i = _
  simp [w,ne,miss]

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Independent tests from separated physical factors -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Tracks
open scoped Classical

private theorem evaluate {a m t : ℕ} {P : Panel a m t} (S : Set P.Labels)
    {h : P.F} {z : Bits (P.F ⊕ Tracks.Mark P.D)} (loc : Local P.q h z)
    (x y : Bits (P.F ⊕ Tracks.Mark P.D)) (eq : ∀ i, P.q i = h → y (.inl i) = x (.inl i)) :
    P.test S z (P.output y) =
      phys P.F (Tracks.Mark P.D) z ⬝ᵥ (P.physical S).indicator (phys P.F (Tracks.Mark P.D) x) := by
  change _ ⬝ᵥ P.coordinates (S.indicator (P.output y)) = _
  rw [physicalValues]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P.q i = h
  · have same : phys _ _ y i = phys _ _ x i := eq i hi
    by_cases mem : i ∈ P.physical S <;> simp [mem,same]
  have off : phys _ _ z i = 0 := loc i hi
  rw [off,zero_mul,zero_mul]

theorem independent :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {J : Type} [Fintype J] (a m t : ℕ) (P : Panel a m t) (S : Set P.Labels)
      (i : J → P.F) (v : J → Mark P.D), (∀ j, i j ∈ P.physical S) →
      (∀ j, v j ≠ .inl P.o) → (∀ j, meets P.T P.q (P.q (i j)) (v j)) →
      (∀ j k, j ≠ k → ¬ far a (P.own (v j)) (P.own (v k))) →
      ∃ z : J → Bits (P.F ⊕ Mark P.D), (∀ j, z j ∈ P.T ∧ Local P.q (P.q (i j)) (z j)) ∧
        P.R.map (LinearMap.pi fun j ↦ P.test S (z j)) = ⊤ := by
  intro J _ a m t P S i v inside ne hit sep
  choose z hz localZ x hx off val using fun j ↦
    factor P.T P.q (P.physical S) (i j) (v j) P.faithful P.parts P.connected (inside j) (hit j)
  refine ⟨z,fun j ↦ ⟨hz j,localZ j⟩,signals _ _ ?_⟩
  intro j
  obtain ⟨y,hy,same,zero⟩ := isolate P.T P.q (P.q (i j)) (v j) (x j)
    P.faithful P.parts (hx j) (off j)
  have mem : P.output y ∈ P.R := (grounded a m t P).2.le ⟨y,hy,rfl⟩
  refine ⟨P.output y,mem,(evaluate S (localZ j) (x j) y same).trans (val j),?_⟩
  intro k nk
  have miss : ¬ TableRegion.meets P.T P.q (P.q (i k)) (v j) := by
    intro meet
    exact sep k j nk ((locality a m t P _ (physical_used (inside k)) _ (ne k) (hit k)).2
      _ (ne j) meet)
  have vanish (e : P.F) (he : P.q e = P.q (i k)) : y (.inl e) = 0 := by
    apply zero e
    · intro eq
      exact miss ((eq.symm.trans he) ▸ hit j)
    rwa [he]
  change P.test S (z k) (P.output y) = 0
  rw [evaluate S (localZ k) 0 y vanish,map_zero,Device.Words.dot,dotProduct_zero]

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A local physical test against constant mark readings -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations TableRegion
open scoped Classical

theorem opposite :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (q : F → F)
      (S : Set F) (e : F) (v o : V), Faithful T → EvenMarks T → Supports T q →
      Connected T q → e ∈ S → v ≠ o → meets T q (q e) v →
      ∃ x ∈ dual T, (∀ i, ¬ meets T q (q i) v → x (.inl i) = 0) ∧
      ∀ y ∈ dual T, ∀ b : ZMod 2,
        (∀ i, q i = q e → y (.inl i) = S.indicator (phys F V x) i) →
        (∀ w, w ≠ o → meets T q (q e) w → y (.inr w) = b) →
        (meets T q (q e) o → b = y (.inr o)) → False := by
  intro F V _ _ T q S e v o faith even parts conn he _ hit
  obtain ⟨z,hz,loc,x,hx,off,test⟩ := factor T q S e v faith parts conn he hit
  obtain ⟨w,hw,same,zero⟩ := isolate T q (q e) v x faith parts hx off
  refine ⟨w,hw,?_,?_⟩
  · intro i miss
    exact zero i (fun h ↦ miss (h.symm ▸ hit)) miss
  intro y hy b physical constant root
  have left : phys F V z ⬝ᵥ phys F V y = 1 := by
    refine Eq.trans ?_ test
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = q e
    · have eq : phys F V w i = phys F V x i := same i hi
      rw [show phys F V y i = _ from physical i hi]
      by_cases mem : i ∈ S <;> simp [mem,eq]
    have vanish : phys F V z i = 0 := loc i hi
    rw [vanish,zero_mul,zero_mul]
  have right : marks F V z ⬝ᵥ marks F V y = 0 := by
    calc
      _ = ∑ j, z (.inr j) * b := by
        apply Finset.sum_congr rfl
        intro j _
        change z (.inr j) * y (.inr j) = _
        by_cases hj : z (.inr j) = 0
        · rw [hj,zero_mul,zero_mul]
        have meet : meets T q (q e) j := ⟨z,hz,loc,hj⟩
        by_cases ne : j = o
        · subst j
          rw [root meet]
        rw [constant j ne meet]
      _ = 0 := by rw [← Finset.sum_mul,even z hz,zero_mul]
  have eq := mem_dual.mp hy z hz
  rw [dotProduct,Fintype.sum_sum_type] at eq
  change phys F V z ⬝ᵥ phys F V y + marks F V z ⬝ᵥ marks F V y = 0 at eq
  rw [left,right,add_zero] at eq
  exact one_ne_zero eq

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Grounding the wall outside the paths hit by a shore -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Relations Subdivision Tracks Wall Perimeter
open scoped Classical

theorem vanish :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion PortCut in
    open Patchwork Fringe Block in
    ∀ r, 2 ≤ r → ∀ (D : Link r → ℕ) (A : Set (Link r)) (o : Site r)
      (u : Bits (Mark D)), (∀ v ∈ roots D A o, u v = 0) →
      (∀ e : Steps D, e.1 ∉ A → diff (ZMod 2) (source (lo r) D) (target (hi r) D) u e = 0) →
        ∀ v, owner D v ∉ exceptions A → u v = 0 := by
  intro r size D A o u pinned flat
  have ends (i : Link r) : u (.inl (lo r i)) = u (.inl (hi r i)) := by
    by_cases hit : i ∈ A
    · rw [pinned _ ⟨_,.inr (.inl ⟨i,hit,rfl⟩),rfl⟩,
        pinned _ ⟨_,.inr (.inr ⟨i,hit,rfl⟩),rfl⟩]
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← pathSum (lo r) (hi r) D u i]
    exact Finset.sum_eq_zero fun j _ ↦ flat ⟨i,j⟩ hit
  have inside (P : Site r) : P ∈ box col row 1 (2*r) 1 r := by
    obtain ⟨a,b,c,d,_⟩ := (wallPoints r).1 P
    exact ⟨a,b,c,d⟩
  have sites (P : Site r) : u (.inl P) = 0 := by
    have same := rectTied r 1 (2*r) 1 r le_rfl (by omega) le_rfl le_rfl (by omega)
      le_rfl (u ∘ Sum.inl) (fun i _ _ ↦ ends i) P (inside P) o (inside o)
    exact same.trans (pinned _ ⟨o,.inl rfl,rfl⟩)
  rintro (P|⟨i,j⟩) away
  · exact sites P
  have out : i ∉ A := fun hi ↦ away ⟨i,hi,rfl⟩
  -- Along a missed path the source of each next step stays at ground.
  have follow (k : Fin (D i + 1)) : u (source (lo r) D ⟨i,k⟩) = 0 := by
    induction k using Fin.induction with
    | zero => exact sites _
    | succ k ih =>
      have eq : u (target (hi r) D ⟨i,k.castSucc⟩) = u (source (lo r) D ⟨i,k.castSucc⟩) :=
        sub_eq_zero.mp (flat ⟨i,k.castSucc⟩ out)
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using eq.trans ih
  exact follow j.succ

theorem rootsBound :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion PortCut in
    open Patchwork Fringe Block in
    ∀ r (D : Link r → ℕ) (A : Set (Link r)) (o : Site r),
      (roots D A o).ncard ≤ 2*A.ncard+1 ∧ (exceptions A).ncard ≤ A.ncard := by
  intro r D A o
  refine ⟨?_,Set.ncard_image_le⟩
  unfold roots
  rw [two_mul]
  exact le_trans Set.ncard_image_le ((Set.ncard_insert_le ..).trans
    (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le)) _))

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Vanishing tests on a physical factor away from blocked sites -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations PotentialTable TableRegion Subdivision Tracks Wall
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {S : Set P.Labels}
    {i : P.F} {x z : Bits (P.F ⊕ Mark P.D)}

/-- On a used factor every physical coordinate of the panel is retained,
so masking to the support of the output preserves the pairing. -/
private theorem test_eq (used : P.q i ∈ P.partsUsed) (loc : Local P.q (P.q i) z)
    (off : ∀ e ∉ S, P.output x e = 0) :
    P.test S z (P.output x) = phys P.F (Mark P.D) z ⬝ᵥ phys P.F (Mark P.D) x := by
  change phys P.F (Mark P.D) z ⬝ᵥ P.coordinates (S.indicator (P.output x)) = _
  rw [physicalValues]
  apply Finset.sum_congr rfl
  intro e _
  by_cases eq : P.q e = P.q i
  · by_cases he : e ∈ P.physical S
    · rw [Set.indicator_of_mem he]
    have mem : Sum.inl e ∈ P.labels :=
      .inl ⟨e,show P.q e ∈ P.partsUsed by rw [eq]; exact used,rfl⟩
    have zero : phys P.F (Mark P.D) x e = 0 :=
      off ⟨.inl e,mem⟩ (fun hit ↦ he ⟨_,hit,rfl⟩)
    rw [Set.indicator_of_notMem he,zero]
  rw [show phys P.F (Mark P.D) z e = 0 from loc e eq,zero_mul,zero_mul]

private theorem potential_zero {b : Site (12*t)}
    (off : ∀ e ∉ S, P.output x e = 0) (zero : P.zeroAt S b x = 0) :
    ∀ w, owner P.lengths w ∉ exceptions (P.groups S) → P.potential x w = 0 := by
  have high := P.high
  apply vanish (12*t) (by omega) P.lengths (P.groups S) b
  · intro v hv
    exact congrFun zero ⟨v,hv⟩
  intro e he
  refine (congrFun (stepValues a m t P x).symm e).trans (off _ ?_)
  exact fun hit ↦ he ⟨P.steps e,⟨e,rfl,rfl⟩,hit⟩

theorem isZero :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels) (b : Site (12*t))
      (i : P.F) (v : Mark P.D) (z : Bits (P.F ⊕ Mark P.D)),
      i ∈ P.physical S → v ≠ .inl P.o → meets P.T P.q (P.q i) v →
      P.own v ∈ P.clear S → z ∈ P.T → Local P.q (P.q i) z →
      ∀ x ∈ P.solutions, (∀ e ∉ S, P.output x e = 0) → P.zeroAt S b x = 0 →
        P.test S z (P.output x) = 0 := by
  intro a m t P S b i v z hi ne hit clear hz loc x hx off zero
  have used := physical_used hi
  have sol : Sum.elim (phys P.F (Mark P.D) x) (marks P.F (Mark P.D) x) ∈ dual P.T := by
    rw [show Sum.elim (phys P.F (Mark P.D) x) (marks P.F (Mark P.D) x) = x by
      ext (i|w) <;> rfl]
    exact hx.1
  rw [test_eq used loc off,elim_dual.mp sol z hz]
  apply Finset.sum_eq_zero
  intro w _
  change z (.inr w) * x (.inr w) = 0
  by_cases nz : z (.inr w) = 0
  · rw [nz,zero_mul]
  apply mul_eq_zero_of_right
  by_cases ground : w = .inl P.o
  · subst w
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,rfl⟩
  have seen : meets P.T P.q (P.q i) w := ⟨z,hz,loc,nz⟩
  have here := locality a m t P (P.q i) used
  have near := (here v ne hit).2 w ground seen
  obtain ⟨u,rfl⟩ := (here w ground seen).1
  exact potential_zero off zero u fun bad ↦
    clear.2 _ ⟨_,bad,(P.shift.owner_node P.D u).symm⟩ near

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Separated clear sites give independent tests on the shore -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Relations Tracks Wall
open scoped Classical

theorem few_of_tests (zero : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels) (b : Site (12*t))
      (i : P.F) (v : Mark P.D) (z : Bits (P.F ⊕ Mark P.D)),
      i ∈ P.physical S → v ≠ .inl P.o → meets P.T P.q (P.q i) v →
      P.own v ∈ P.clear S → z ∈ P.T → Local P.q (P.q i) z →
      ∀ x ∈ P.solutions, (∀ e ∉ S, P.output x e = 0) → P.zeroAt S b x = 0 →
        P.test S z (P.output x) = 0)) (indep : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ {J : Type} [Fintype J] (a m t : ℕ) (P : Panel a m t) (S : Set P.Labels)
      (i : J → P.F) (v : J → Mark P.D), (∀ j, i j ∈ P.physical S) →
      (∀ j, v j ≠ .inl P.o) → (∀ j, meets P.T P.q (P.q (i j)) (v j)) →
      (∀ j k, j ≠ k → ¬ far a (P.own (v j)) (P.own (v k))) →
      ∃ z : J → Bits (P.F ⊕ Mark P.D), (∀ j, z j ∈ P.T ∧ Local P.q (P.q (i j)) (z j)) ∧
        P.R.map (LinearMap.pi fun j ↦ P.test S (z j)) = ⊤)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (S : Set P.Labels) (A : Set (Site P.r)),
      A ⊆ P.clear S → (∀ u ∈ A, ∀ w ∈ A, u ≠ w → ¬ far a u w) →
        A.ncard ≤ cutOrder P.R S + (2*(P.groups S).ncard+1) := by
  intro a m t P S A sub separate
  choose i physical v ne owner hit using fun j : A ↦ (sub j.property).1
  have apart (j k : A) (diff : j ≠ k) : ¬ far a (P.own (v j)) (P.own (v k)) := by
    rw [owner,owner]
    exact separate j j.property k k.property (fun eq ↦ diff (Subtype.ext eq))
  obtain ⟨z,valid,onto⟩ := indep a m t P S i v physical ne hit apart
  obtain ⟨b,_⟩ := PortCut.corner (12*t) (by have := P.high; omega)
  let g := LinearMap.pi fun j ↦ P.test S (z j)
  have mask (x : Bits P.Labels) : g (S.indicator x) = g x := by
    have twice : S.indicator (S.indicator x) = S.indicator x := by
      funext e
      by_cases he : e ∈ S <;> simp [he]
    funext j
    simp only [g,LinearMap.pi_apply,Panel.test,LinearMap.coe_mk,AddHom.coe_mk,twice]
  have full : (P.solutions.map P.output).map g = ⊤ := by
    rw [(grounded a m t P).1]
    exact onto
  have bound := readRank P.solutions P.output S (P.zeroAt S b) g mask full (by
    intro x hx off rootsZero
    funext j
    have clear : P.own (v j) ∈ P.clear S := by rw [owner]; exact sub j.property
    exact zero a m t P S b (i j) (v j) (z j) (physical j) (ne j) (hit j) clear
      (valid j).1 (valid j).2 x hx off rootsZero)
  rw [Nat.card_coe_set_eq,(grounded a m t P).1,Nat.card_coe_set_eq] at bound
  exact bound.trans (Nat.add_le_add_left (rootsBound _ P.lengths (P.groups S) b).1 _)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Packing and the number of sites in a union of boxes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem few :
    ∀ a m t (P : Panel a m t) (S : Set P.Labels) (A : Set (Site P.r)),
      A ⊆ P.clear S → (∀ u ∈ A, ∀ w ∈ A, u ≠ w → ¬ far a u w) →
        A.ncard ≤ cutOrder P.R S + (2*(P.groups S).ncard+1) := few_of_tests isZero independent

theorem count :
    ∀ a r (A S : Set (Site r)), (∀ u ∈ S, ∃ v ∈ A, far a u v) →
      S.ncard ≤ A.ncard * ((2*a+1)*(2*a+1)) := by
  intro a r A S cov
  have lift (u : S) : ∃ v : A, far a u.val v.val := by
    obtain ⟨v,hv,h⟩ := cov _ u.property
    exact ⟨⟨v,hv⟩,h⟩
  choose v hv using lift
  unfold far within close at hv
  let f : S → A × Fin (2*a+1) × Fin (2*a+1) := fun u ↦
    (v u, ⟨col u.val + a - col (v u).val, by have := hv u; omega⟩,
      ⟨row u.val + a - row (v u).val, by have := hv u; omega⟩)
  have inj : Injective f := by
    intro u w eq
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at eq
    have hu := hv u
    have hw := hv w
    obtain ⟨e,hx,hy⟩ := eq
    rw [e] at hu hx hy
    exact Subtype.ext ((wallPoints r).2.2 _ _ (by omega) (by omega))
  simpa only [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ inj

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # The steps and potentials of a window inside a panel -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Replication Subdivision Wall Perimeter
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t}

theorem linkLoc {e : P.Labels} {i : Steps P.D} (eq : e.val = Sum.inr i) :
    P.loc e = {lo P.r i.1,hi P.r i.1} := by
  rcases e.property with ⟨_,_,he⟩ | ⟨_,⟨k,rfl⟩,he⟩
  · exact (Sum.inl_ne_inr (he.trans eq)).elim
  have val : P.steps k = e := Subtype.ext he
  have stepEq : step P.D P.l k = i := Sum.inr.inj (he.trans eq)
  rw [← val,stepSites a m t P k,← stepEq]
  simp only [step,P.shift.left,P.shift.right]

private theorem link_exists (W : Window P) : Nonempty (Link W.h) := by
  obtain ⟨_,e,_⟩ := Brick.place W.h
  have high := W.high
  let i : Fin (W.h-1) := ⟨0,by omega⟩
  exact ⟨e (i,i) 0⟩

theorem drawn :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations PotentialTable TableRegion Tracks PortCut in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (W : Window P), Injective W.edges ∧
      copies P.R W.edges = paths (ZMod 2) (lo W.h) (hi W.h) (P.D ∘ W.l) ∧
      W.streets.Nonempty ∧ W.streets ⊆ P.withinSet W.tiles ∧
      ∀ e : P.Labels, (∃ i, e.val = Sum.inr i) → P.loc e ⊆ W.tiles → e ∈ W.streets := by
  intro a m t P W
  obtain ⟨inj,_,_,_,eq⟩ := restrict P.r W.h W.x W.y P.D W.p W.l W.placed
  refine ⟨fun _ _ h ↦ inj (Sum.inr.inj (congrArg Subtype.val h)),?_,?_,?_,?_⟩
  · have full : copies (wallSpace P.D P.T) Sum.inr =
        paths (ZMod 2) (lo P.r) (hi P.r) P.D := PotentialTable.projection _ _ P.T P.faithful
    rw [← eq,← full,copies_comp]
    exact copies_comp (wallSpace P.D P.T) Subtype.val W.edges
  · obtain ⟨i⟩ := link_exists W
    exact ⟨_,⟨i,0⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩
    change P.loc (W.edges i) ⊆ Set.range W.p
    rw [linkLoc (i := step P.D W.l i) rfl]
    simp only [step,W.placed.left,W.placed.right]
    exact Set.insert_subset (Set.mem_range_self _) (Set.singleton_subset_iff.mpr
      (Set.mem_range_self _))
  rintro e ⟨⟨i,j⟩,he⟩ sub
  rw [linkLoc he] at sub
  have inside : i ∈ Set.range W.l := (fill _ _ _ _ W.p W.l W.placed).2 i
    (sub (Set.mem_insert ..)) (sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨k,rfl⟩ := inside
  exact ⟨⟨k,j⟩,Subtype.ext he.symm⟩

theorem equalized :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations PotentialTable TableRegion Tracks PortCut in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (W : Window P) (x : Bits (P.F ⊕ Mark P.D)),
      (∀ e ∈ W.streets, P.output x e = 0) →
        ∃ b, ∀ v ∈ W.nodes, x (.inr v) = b := by
  intro a m t P W x flat
  obtain ⟨i⟩ := link_exists W
  let o := lo W.h i
  let u := fun v ↦ x (.inr (node P.D W.p W.l v))
  let b := u (.inl o)
  let w := fun v ↦ u v - b
  obtain ⟨_,_,left,right,_⟩ := restrict P.r W.h W.x W.y P.D W.p W.l W.placed
  refine ⟨b,?_⟩
  rintro _ ⟨v,rfl⟩
  apply sub_eq_zero.mp
  refine vanish W.h W.high (P.D ∘ W.l) ∅ o w ?_ ?_ v (by simp [exceptions])
  · simp [roots,w,b]
  intro e _
  have h := flat (W.edges e) ⟨e,rfl⟩
  change x (.inr (target (hi P.r) P.D (step P.D W.l e))) -
    x (.inr (source (lo P.r) P.D (step P.D W.l e))) = 0 at h
  rw [left,right,sub_eq_zero] at h
  change w (target (hi W.h) (P.D ∘ W.l) e) - w (source (lo W.h) (P.D ∘ W.l) e) = 0
  unfold w u
  rw [h,sub_self]

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A uniform site bound for small shores of order at most two -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem net :
    ∀ a m t (P : Panel a m t) (S : Set P.Labels), ∃ A : Set (Site P.r),
      A.ncard ≤ cutOrder P.R S + 4*(P.groups S).ncard+1 ∧
      ∀ u ∈ P.sites S, ∃ v ∈ A, far a u v := net_of_few few

theorem bounded :
    ∀ a m t (P : Panel a m t) (S : Set P.Labels), cutOrder P.R S ≤ 2 →
      Brick.Small (Brick.strands P.steps) (Brick.allowance 10) S →
        (P.sites S).ncard ≤ siteLimit a := by
  intro a m t P S order small
  obtain ⟨A,ha,cov⟩ := net a m t P S
  apply (count a P.r A _ cov).trans
  unfold siteLimit
  apply Nat.mul_le_mul_right
  change (P.groups S).ncard ≤ Brick.allowance 10 at small
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Clearance and occupied sites around the middle of a panel -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall Subdivision PortCut

theorem hub :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t), ∃ c, P.central c := by
  intro a m t P
  have size := P.high
  obtain ⟨width,height⟩ := panelSize P
  exact (wallPoints P.r).2.1 (P.x + 12*t) (P.y + 6*t) (by unfold Point; split_ifs <;> omega)

theorem clearance :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r), P.central c →
      (∀ v, far t c v → P.deep v t) ∧
      (∀ v ∈ P.sites P.B, ¬ far t c v) := by
  rintro a m t P c ⟨cx,cy⟩
  have size := P.high
  obtain ⟨width,height⟩ := panelSize P
  constructor
  · intro v near
    unfold far within close at near
    refine ⟨by unfold depth; omega,?_⟩
    intro w hw
    unfold far within close at hw
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq]
    omega
  intro v hv near
  rw [sites] at hv
  obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨_,⟨i,out,rfl⟩,eq⟩ := he
  rw [linkLoc eq.symm] at loc
  simp only [step,P.shift.left,P.shift.right,Set.mem_insert_iff,Set.mem_singleton_iff] at loc
  have adj := (wallSteps _ _ _).mp ⟨i.1,rfl,rfl⟩
  apply out
  change lo _ i.1 ∈ square (12*t) (10*t) (4*t) (4*t)
  simp only [square,Set.mem_ofPred_eq]
  rcases loc with rfl|rfl <;>
    simp only [far,within,close,P.shift.column,P.shift.level] at near <;> omega

theorem occupied :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication PotentialTable TableRegion Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t), ∀ v ∈ P.interior, ∃ e, v ∈ P.loc e := by
  intro a m t P v hv
  have size := P.high
  obtain ⟨width,height⟩ := panelSize P
  have point : Point P.r (col v+1) (row v) := by
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq] at hv
    unfold Point
    split_ifs <;> omega
  obtain ⟨w,wx,wy⟩ := (wallPoints P.r).2.1 _ _ point
  obtain ⟨i,left,_⟩ := (wallSteps P.r v w).mpr (.inl ⟨wx.symm,wy.symm⟩)
  let e : Steps P.D := ⟨i,0⟩
  have retained : e ∈ Set.range (step P.D P.l) := by
    by_contra miss
    have absent := (omitted P.r P.x P.y t P.D P.p P.l (by omega) P.shift e miss).1
    exact absent (show lo P.r i ∈ P.interior from left.symm ▸ hv)
  have mem : Sum.inr e ∈ P.labels := .inr ⟨e,retained,rfl⟩
  refine ⟨⟨_,mem⟩,?_⟩
  rw [linkLoc (i := e) rfl]
  exact .inl left.symm

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Determining the constant potential of the annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations PotentialTable TableRegion Tracks Wall PortCut Perimeter Finset
open scoped Classical

/-- A factor that sees ground forces the common potential at all its other
active vertices to vanish whenever its physical entries are zero. -/
theorem force {F V : Type} [Fintype F] [Fintype V]
    {T : Relations.Rel F V} {q : F → F} {h : F} {o : V} {x : Bits (F ⊕ V)}
    {b : ZMod 2} (even : EvenMarks T) (sees : meets T q h o) (sol : x ∈ dual T)
    (ground : x (.inr o) = 0) (zero : ∀ i, q i = h → x (.inl i) = 0)
    (same : ∀ v, v ≠ o → meets T q h v → x (.inr v) = b) : b = 0 := by
  obtain ⟨z,hz,loc,nz⟩ := sees
  have physZero : phys F V z ⬝ᵥ phys F V x = 0 := by
    apply sum_eq_zero
    intro i _
    change z (.inl i) * x (.inl i) = 0
    by_cases eq : q i = h
    · rw [zero i eq,mul_zero]
    rw [loc i eq,zero_mul]
  have valid : Sum.elim (phys F V x) (marks F V x) ∈ dual T := by
    rw [show Sum.elim (phys F V x) (marks F V x) = x by ext (i|v) <;> rfl]
    exact sol
  have dotZero := (elim_dual.mp valid z hz).symm.trans physZero
  let k : Bits V := fun _ ↦ b
  have flat : marks F V z ⬝ᵥ k = 0 := by
    change ∑ v, z (.inr v) * b = 0
    rw [← sum_mul,even z hz,zero_mul]
  have eq : marks F V z ⬝ᵥ (k - marks F V x) = 0 := by
    rw [dotProduct_sub,flat,dotZero,sub_zero]
  change ∑ v, z (.inr v) * (b - x (.inr v)) = 0 at eq
  rw [sum_eq_single_of_mem o (mem_univ _),ground,sub_zero] at eq
  · exact (mul_eq_zero.mp eq).resolve_left nz
  intro v _ ne
  by_cases read : z (.inr v) = 0
  · rw [read,zero_mul]
  rw [same v ne ⟨z,hz,loc,read⟩,sub_self,mul_zero]

variable {a m t : ℕ} {P : Panel a m t} {c : Site P.r} {u : ℕ}

/-- A square set four radii to the right of the centre has enough
clearance that every nearby site belongs to the prescribed ring. -/
theorem odd_in_gap (large : 4*(a+m+10) ≤ u) (deep : P.deep c (8*u))
    (positive : m ≠ 0) :
    ∃ h ∈ P.partsUsed, ∃ v, v ≠ .inl P.o ∧ meets P.T P.q h v ∧
      meets P.T P.q h (.inl P.o) ∧
      ∀ w, far a (P.own v) w → w ∈ ring c (3*u) (5*u) := by
  have mode := P.mode
  rw [Mode,ite_eq_right positive] at mode
  have room' : room P.r (col c+4*u) (row c) m := by
    have bounds := deep.1
    unfold depth at bounds
    unfold room
    omega
  have sub : square P.r (col c+4*u) (row c) m ⊆ P.interior := by
    intro v hv
    apply deep.2
    simp only [square,Set.mem_ofPred_eq] at hv
    unfold far within close
    omega
  obtain ⟨v,hv,h,⟨w,rfl,hit⟩,ground⟩ := mode _ _ room' sub
  have inside := sub hv
  have ne : w ≠ .inl P.o := by
    rintro rfl
    exact P.outside inside
  refine ⟨h,⟨_,inside,w,rfl,hit⟩,w,ne,hit,ground,?_⟩
  intro y near
  simp only [square,Set.mem_ofPred_eq] at hv
  simp only [Panel.own,ring,Set.mem_ofPred_eq,far,within,close] at near ⊢
  omega

theorem admissible :
    open Matrix Module Function Cap Saturation in
    open Replication Subdivision in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
      ∀ x ∈ P.solutions, (∀ e ∉ S ∪ T, P.output x e = 0) →
        ∀ b, (∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b) → P.allowed b := by
  intro a m t P c u S T large deep gap x hx off b ann h used ground
  by_cases pos : m = 0
  · have mode := P.mode
    rw [Mode,ite_eq_left pos] at mode
    obtain ⟨v,hv,active⟩ := used
    exact (Set.disjoint_left.mp mode hv ⟨h,active,ground⟩).elim
  obtain ⟨j,hj,v,ne,hit,sees,near⟩ := odd_in_gap large deep pos
  refine force P.even sees hx.1 (congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,rfl⟩) ?_ ?_
  · intro i hi
    have mem : Sum.inl i ∈ P.labels :=
      .inl ⟨i,show P.q i ∈ P.partsUsed by rw [hi]; exact hj,rfl⟩
    let e : P.Labels := ⟨.inl i,mem⟩
    have atSite (A : Set P.Labels) (he : e ∈ A) : P.own v ∈ P.sites A := by
      exact .inl (.inl ⟨i,⟨e,he,rfl⟩,v,ne,rfl,by rw [hi]; exact hit⟩)
    have atRing := near (P.own v) (by simp [far,within,close])
    apply off e
    rintro (hs|ht)
    · have low := gap.1 _ (atSite _ hs)
      apply atRing.2
      unfold far within close at low ⊢
      omega
    have high := atRing.1
    apply gap.2 _ (atSite _ ht)
    unfold far within close at high ⊢
    omega
  intro w nw seen
  exact ann w (near _ ((locality a m t P j hj v ne hit).2 w nw seen))

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A physical factor linked to the streets follows their side of a mask -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Tracks
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {W : Window P} {S : Set P.Labels}

private theorem masked_entry {x y : Bits (P.F ⊕ Tracks.Mark P.D)}
    (mask : ∀ e ∈ P.withinSet W.tiles, P.output y e = S.indicator (P.output x) e)
    {j : P.F} (seen : W.sees (P.q j)) :
    y (.inl j) = (P.physical S).indicator (phys P.F (Tracks.Mark P.D) x) j := by
  have mem : Sum.inl j ∈ P.labels := .inl ⟨j,seen.1,rfl⟩
  let e : P.Labels := ⟨.inl j,mem⟩
  have inside : e ∈ P.withinSet W.tiles := by
    change P.loc e ⊆ W.tiles
    rw [physicalSites a m t P e j rfl]
    rintro _ ⟨v,ne,rfl,hit⟩
    obtain ⟨w,rfl⟩ := seen.2 v ne hit
    exact ⟨_,(W.placed.owner_node P.D w).symm⟩
  have iff : j ∈ P.physical S ↔ e ∈ S := by
    constructor
    · rintro ⟨d,hd,eq⟩
      exact (show d = e from Subtype.ext eq) ▸ hd
    exact fun h ↦ ⟨e,h,rfl⟩
  refine (mask e inside).trans ?_
  by_cases he : e ∈ S
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem (iff.mpr he)]
    rfl
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem (mt iff.mp he)]

theorem attach_of_equalized (eq : (
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (W : Window P) (x : Bits (P.F ⊕ Mark P.D)),
      (∀ e ∈ W.streets, P.output x e = 0) →
        ∃ b, ∀ v ∈ W.nodes, x (.inr v) = b)) :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (W : Window P) (S : Set P.Labels),
      Mask P.R (P.withinSet W.tiles) S → W.streets ⊆ Sᶜ →
        ∀ i ∈ P.physical S, ¬ W.links (P.q i) := by
  intro a m t P W S mask out i hi link
  obtain ⟨seen,v,ne,hit,other⟩ := link
  obtain ⟨x,hx,zero,opp⟩ := opposite P.T P.q (P.physical S) i v (.inl P.o)
    P.faithful P.even P.parts P.connected hi ne hit
  obtain ⟨z,hz,masked⟩ := mask (P.output x) ((grounded a m t P).2.le ⟨_,hx,rfl⟩)
  rw [← (grounded a m t P).1] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨b,constant⟩ := eq a m t P W y fun e he ↦
    (masked e ((drawn a m t P W).2.2.2.1 he)).trans (Set.indicator_of_notMem (out he) _)
  refine opp y hy.1 b (fun j hj ↦ masked_entry masked (hj.symm ▸ seen))
    (fun w nw hw ↦ constant w (seen.2 w nw hw)) ?_
  intro root
  obtain ⟨g,hg,ground,miss⟩ := other root
  have atRoot : y (.inr (.inl P.o)) = 0 := congrFun (LinearMap.mem_ker.mp hy.2) ⟨_,rfl⟩
  rw [atRoot]
  refine force P.even ground hy.1 atRoot ?_ (fun w nw hw ↦ constant w (hg.2 w nw hw))
  intro j hj
  rw [masked_entry (j := j) masked (hj.symm ▸ hg)]
  by_cases h : j ∈ P.physical S
  · rw [Set.indicator_of_mem h]
    exact zero j (by rwa [hj])
  exact Set.indicator_of_notMem h _

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # A second factor seeing ground in a sufficiently large window -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem nearLink :
    ∀ a m t (P : Panel a m t) (W : Window P) (c : Site P.r) (u : ℕ),
      4*(a+m+10) ≤ u → P.deep c (8*u) →
      (∀ v, far (8*u) c (P.own v) → v ∈ W.nodes) →
      ∀ h ∈ P.partsUsed, ∀ v, v ≠ .inl P.o → meets P.T P.q h v →
        far u c (P.own v) → W.links h := by
  intro a m t P W c u large deep nodes h used v ne hit near
  refine ⟨⟨used,?_⟩,v,ne,hit,?_⟩
  · intro w nw hw
    apply nodes
    have dist := (locality a m t P h used v ne hit).2 w nw hw
    unfold far within close at dist near ⊢
    omega
  intro atGround
  have pos : m ≠ 0 := by
    intro eq
    have mode := P.mode
    rw [Mode,ite_eq_left eq] at mode
    obtain ⟨w,hw,act⟩ := used
    exact Set.disjoint_left.mp mode hw ⟨h,act,atGround⟩
  obtain ⟨g,hg,w,nw,hw,seen,clear⟩ := odd_in_gap large deep pos
  have tie := (locality a m t P g hg w nw hw).2
  refine ⟨g,⟨hg,?_⟩,seen,?_⟩
  · intro z nz active
    apply nodes
    have d := (clear _ (tie z nz active)).1
    unfold far within close at d ⊢
    omega
  intro hv
  apply (clear _ (tie v ne hv)).2
  unfold far within close at near ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Shore separation, duality and the components of the supported pieces -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Block Clique Focus
open scoped Classical

variable {E : Type}

private theorem dual_closed [Fintype E] {U : Space E} {S : Set E} (closed : ClosedOn U S) :
    ClosedOn (dual U) S := by
  intro x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Device.Words.dot]
  exact mem_dual.mp hx _ (closed y hy)

/-- Pinning the complement before restricting to a set converts a
supported split into closure under the corresponding indicator. -/
private theorem section_closed {U : Space E} {S T : Set E} (split : Splits U S T) :
    ClosedOn (sectionSpace U (S ∪ T)) (Subtype.val ⁻¹' S) := by
  intro x hx
  obtain ⟨y,hy,zero,rfl⟩ := mem_sectionSpace.mp hx
  refine mem_sectionSpace.mpr ⟨S.indicator y,
    split y hy (fun e he ↦ congrFun zero ⟨e,he⟩),?_,?_⟩
  · funext i
    exact Set.indicator_of_notMem (show i.val ∉ S from fun h ↦ i.property (.inl h)) y
  funext i
  by_cases h : i.val ∈ S <;> simp [restrictCoords,Set.indicator,h]

theorem dualSplit :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E), Disjoint S T →
      (Apart U S T ↔ Splits (dual U) S T) := by
  intro E _ U S T dis
  constructor
  · intro apart z hz off
    refine mem_dual.mpr fun x hx ↦ ?_
    obtain ⟨y,hy,same,zero⟩ := apart x hx
    refine Eq.trans ?_ (mem_dual.mp hz y hy)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [same i hi,Set.indicator_of_mem hi]
    rw [Set.indicator_of_notMem hi,mul_zero]
    by_cases ht : i ∈ T
    · rw [zero i ht,zero_mul]
    rw [off i (by simp [hi,ht]),mul_zero]
  intro split x hx
  have closed := dual_closed (section_closed split)
  rw [← dual_project,dual_dual] at closed
  obtain ⟨y,hy,eq⟩ := mem_project.mp (closed _ (mem_project.mpr ⟨x,hx,rfl⟩))
  refine ⟨y,hy,?_,?_⟩
  · intro e he
    let i : ↥(S ∪ T) := ⟨e,.inl he⟩
    exact (congrFun eq i).trans (Set.indicator_of_mem
      (show i ∈ Subtype.val ⁻¹' S from he) _)
  intro e he
  let i : ↥(S ∪ T) := ⟨e,.inr he⟩
  exact (congrFun eq i).trans (Set.indicator_of_notMem
    (show i ∉ Subtype.val ⁻¹' S from Set.disjoint_right.mp dis he) _)

theorem uncut :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe in
    ∀ {E J : Type} [Fintype E] (U : Space E) (z : E → J), QuotientDevice.Clean U z →
      ∀ (c : J) (S T : Set E), S ∪ T = fiber z c → Splits U S T → S.Nonempty → S = fiber z c := by
  intro E J _ U z clean c S T eq split live
  have sub : S ⊆ fiber z c := eq ▸ Set.subset_union_left
  obtain ⟨e,he⟩ := live
  have comp := clean e
  rw [show z e = c from sub he] at comp
  apply comp.2.2 S sub ⟨e,he⟩
  apply dual_closed
  intro x hx
  have mem : S.indicator x ∈ U := by
    have h := split ((fiber z c).indicator x) (hx {c}) (fun i hi ↦
      Set.indicator_of_notMem (show i ∉ fiber z c from eq ▸ hi) x)
    have same : S.indicator ((fiber z c).indicator x) = S.indicator x := by
      funext i
      by_cases hi : i ∈ S
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi,Set.indicator_of_mem (sub hi)]
      simp [hi]
    rwa [same] at h
  intro B
  have mask : (z ⁻¹' B).indicator (S.indicator x) = if c ∈ B then S.indicator x else 0 := by
    funext i
    by_cases hi : i ∈ S
    · simp [Set.indicator,hi,show z i = c from sub hi,ite_apply]
    simp [Set.indicator,hi,ite_apply]
  rw [mask]
  split
  · exact mem
  exact U.zero_mem

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Independence in both polarities between the two sides of a square annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem gap_disjoint {S T : Set P.Labels} {c : Site P.r} {u : ℕ} (gap : P.gap c u S T) :
    Disjoint (P.sites S) (P.sites T) ∧ Disjoint S T := by
  have dis : Disjoint (P.sites S) (P.sites T) := by
    refine Set.disjoint_left.mpr fun v hv ht ↦ gap.2 _ ht ?_
    have hit := gap.1 v hv
    unfold far within close at hit ⊢
    omega
  refine ⟨dis,Set.disjoint_left.mpr fun e he ht ↦ ?_⟩
  obtain ⟨v,hv⟩ := (located a m t P e).1
  rw [sites a m t P S,sites a m t P T] at dis
  exact Set.disjoint_left.mp dis (Set.mem_iUnion₂.mpr ⟨e,he,hv⟩)
    (Set.mem_iUnion₂.mpr ⟨e,ht,hv⟩)

theorem constant :
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
      ∀ x : Bits (P.F ⊕ Mark P.D), (∀ e ∉ S ∪ T, P.output x e = 0) →
        ∃ b, ∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b := constant_of_belt belt

theorem annulus_of_slice (cut : (
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
      ∀ x ∈ P.solutions, (∀ e ∉ S ∪ T, P.output x e = 0) →
        ∀ b, (∀ v, P.own v ∈ ring c (3*u) (5*u) → x (.inr v) = b) → P.allowed b →
          S.indicator (P.output x) ∈ P.R)) :
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
        Apart P.R S T ∧ Apart (dual P.R) S T := by
  intro a m t P c u S T big deep gap
  obtain ⟨dis,sep⟩ := gap_disjoint gap
  refine ⟨primal a m t P S T dis,(dualSplit _ S T sep).mpr ?_⟩
  rw [dual_dual]
  intro y hy zero
  rw [← (grounded a m t P).1] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨b,hb⟩ := constant a m t P c u S T big deep gap x zero
  exact cut a m t P c u S T big deep gap x hx zero b hb
    (admissible a m t P c u S T big deep gap x hx zero b hb)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Independence on opposite sides of a vacant band -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem annulus :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
        Apart P.R S T ∧ Apart (dual P.R) S T := annulus_of_slice slice

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # An annular gap cannot separate a connected piece -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem Panel.deep.mono {c : Site P.r} {d k : ℕ}
    (deep : P.deep c d) (le : k ≤ d) : P.deep c k := by
  constructor
  · have := deep.1
    unfold depth at this ⊢
    omega
  exact fun v hv ↦ deep.2 v (by unfold far within close at hv ⊢; omega)

theorem enclosed_of_annulus (sep : (
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (S T : Set P.Labels),
      4*(a+m+10) ≤ u → P.deep c (8*u) → P.gap c u S T →
        Apart P.R S T ∧ Apart (dual P.R) S T)) (holes : (
    ∀ r (c : Site r) (d n : ℕ) (A : Set (Site r)), A.ncard ≤ n →
      ∃ u, d ≤ u ∧ 8*u ≤ d * 8^(n+1) ∧ Disjoint A (ring c u (8*u)))) (parts : (
    ∀ a m t (P : Panel a m t) (c : Site P.r) (u : ℕ) (A : Set P.Labels),
      a+1 ≤ u → Disjoint (P.sites A) (ring c u (8*u)) →
        ∃ S T, S ∪ T = A ∧ P.gap c u S T)) :
    ∀ a m t (P : Panel a m t) (c : Site P.r) (L : Space P.Labels)
      (z : P.Labels → P.Labels) (i : P.Labels),
      P.deep c (reach a m) → Device.Polarity P.R L → QuotientDevice.Clean L z →
      (P.sites (fiber z i)).ncard ≤ siteLimit a → c ∈ P.sites (fiber z i) →
        ∀ v ∈ P.sites (fiber z i), far (reach a m) c v := by
  intro a m t P c L z i deep pol clean small hc
  obtain ⟨u,big,le,miss⟩ := holes P.r c (start a m) _ _ small
  change 8*u ≤ reach a m at le
  unfold start at big
  obtain ⟨S,T,eq,gap⟩ := parts a m t P c u _ (by omega) miss
  have live : S.Nonempty := by
    rw [← eq,sites a m t P _] at hc
    obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hc
    rcases he with h|h
    · exact ⟨e,h⟩
    have inc : c ∈ P.sites T := by
      rw [sites a m t P _]
      exact Set.mem_iUnion₂.mpr ⟨e,h,loc⟩
    exact (gap.2 c inc (by unfold far within close; omega)).elim
  have dis := (gap_disjoint gap).2
  obtain ⟨pri,du⟩ := sep a m t P c u S T big (deep.mono le) gap
  have split : Splits L S T := by
    rcases pol with rfl|rfl
    · simpa only [dual_dual] using (dualSplit (dual P.R) S T dis).mp du
    exact (dualSplit P.R S T dis).mp pri
  rw [← uncut L z clean i S T eq split live]
  intro v hv
  have near := gap.1 v hv
  unfold far within close at near ⊢
  omega

theorem diameter_of_enclosed (enc : (
    ∀ a m t (P : Panel a m t) (c : Site P.r) (L : Space P.Labels)
      (z : P.Labels → P.Labels) (i : P.Labels),
      P.deep c (reach a m) → Device.Polarity P.R L → QuotientDevice.Clean L z →
      (P.sites (fiber z i)).ncard ≤ siteLimit a → c ∈ P.sites (fiber z i) →
        ∀ v ∈ P.sites (fiber z i), far (reach a m) c v)) :
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
      Brick.Model P.R L P.lengths P.steps z s f →
      ∀ i, ∀ c ∈ P.sites (fiber z i), P.deep c (reach a m) →
        ∀ v ∈ P.sites (fiber z i), far (reach a m) c v := by
  intro a m t P M _ L z s f model i c hc deep
  obtain ⟨order,small⟩ := model.small i
  refine enc a m t P c L z i deep model.polarity model.clean
    (bounded a m t P _ ?_ small) hc
  rcases model.polarity with rfl|rfl
  · exact order
  rwa [cutOrder_dual] at order

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Bounded diameter for pieces away from the perimeter -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem enclosed :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (c : Site P.r) (L : Space P.Labels)
      (z : P.Labels → P.Labels) (i : P.Labels),
      P.deep c (reach a m) → Device.Polarity P.R L → QuotientDevice.Clean L z →
      (P.sites (fiber z i)).ncard ≤ siteLimit a → c ∈ P.sites (fiber z i) →
        ∀ v ∈ P.sites (fiber z i), far (reach a m) c v := enclosed_of_annulus annulus hole partition

theorem diameter :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
      Brick.Model P.R L P.lengths P.steps z s f →
      ∀ i, ∀ c ∈ P.sites (fiber z i), P.deep c (reach a m) →
        ∀ v ∈ P.sites (fiber z i), far (reach a m) c v := diameter_of_enclosed enclosed

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Alignment on a disk and on the whole panel -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall
open scoped Classical

theorem disk_of_alignment (align : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (W : Window P) (L : Space P.Labels) (D A : Set P.Labels),
      Device.Polarity P.R L → P.touches W.tiles ⊆ D → A ⊆ D →
      (∀ e ∈ A, W.related e) →
        Together L D A ∧ ∀ w, 1 ≤ w → Brick.height w ≤ W.h → w < branchWidth (project L D))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels) (c : Site P.r) (u : ℕ)
      (D : Set P.Labels), 4*(a+m+10) ≤ u → P.deep c (80*u) → Device.Polarity P.R L →
      P.touches (ball c (80*u)) ⊆ D →
        Together L D (P.touches (ball c u)) ∧
          ∀ w, 1 ≤ w → Brick.height w ≤ 8*u → w < branchWidth (project L D) := by
  intro a m t P L c u D large deep pol contains
  obtain ⟨W,high,inner,outer,nodes⟩ := frame a m t P c (8*u) (by omega)
    (deep.mono (by omega))
  have touches : P.touches W.tiles ⊆ D := by
    rintro e ⟨v,hv,atTile⟩
    exact contains ⟨v,hv,show far (80*u) c v by
      have near := outer _ atTile
      unfold far within close at near ⊢
      omega⟩
  have allNear (e) (he : e ∈ P.touches (ball c u)) : P.loc e ⊆ W.tiles := by
    obtain ⟨v,hv,near⟩ := he
    change far u c v at near
    intro w hw
    have dist := (located a m t P e).2.2 v hv w hw
    apply inner
    unfold far within close at near dist ⊢
    omega
  have sub : P.touches (ball c u) ⊆ D := by
    intro e he
    obtain ⟨v,hv⟩ := (located a m t P e).1
    exact touches ⟨v,hv,allNear e he hv⟩
  have rel : ∀ e ∈ P.touches (ball c u), W.related e := by
    intro e he
    rcases e.property with ⟨i,used,eq⟩|⟨d,_,eq⟩
    · refine .inr ⟨i,eq.symm,?_⟩
      obtain ⟨w,hw,near⟩ := he
      rw [physicalSites a m t P e i eq.symm] at hw
      obtain ⟨v,ne,rfl,hit⟩ := hw
      exact nearLink a m t P W c u large (deep.mono (by omega)) nodes _ used v ne hit near
    exact .inl ((drawn a m t P W).2.2.2.2 e ⟨d,eq.symm⟩ (allNear e he))
  obtain ⟨together,width⟩ := align a m t P W L D _ pol touches sub rel
  exact ⟨together,fun w pos fit ↦ width w pos (fit.trans high)⟩

theorem universal_of_alignment (align : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (W : Window P) (L : Space P.Labels) (D A : Set P.Labels),
      Device.Polarity P.R L → P.touches W.tiles ⊆ D → A ⊆ D →
      (∀ e ∈ A, W.related e) →
        Together L D A ∧ ∀ w, 1 ≤ w → Brick.height w ≤ W.h → w < branchWidth (project L D))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) (L : Space P.Labels), 4*(a+m+10) ≤ t → Device.Polarity P.R L →
      Together L Set.univ Set.univ := by
  intro a m t P L large pol
  have rel (e : P.Labels) (_ : e ∈ Set.univ) : P.all.related e := by
    rcases e.property with ⟨i,used,eq⟩|⟨d,_,eq⟩
    · exact .inr ⟨i,eq.symm,allLink a m t P large _ used⟩
    exact .inl ((drawn a m t P P.all).2.2.2.2 e ⟨d,eq.symm⟩ (located a m t P e).2.1)
  exact (align a m t P P.all L _ _ pol (Set.subset_univ _) Set.Subset.rfl rel).1

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Keeping central pieces away from the perimeter -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem loc_le_sites {S : Set P.Labels} {e : P.Labels} (he : e ∈ S) :
    P.loc e ⊆ P.sites S := by
  rw [sites]
  exact fun _ h ↦ Set.mem_iUnion₂.mpr ⟨e,he,h⟩

theorem sites_mono {S D : Set P.Labels} (h : S ⊆ D) : P.sites S ⊆ P.sites D := by
  rw [sites]
  intro u hu
  obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hu
  exact loc_le_sites (h he) loc

theorem central :
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
      Brick.Model P.R L P.lengths P.steps z s f →
      ∀ c, P.central c → ∀ d, d + reach a m ≤ t →
        ∀ X ⊆ ball c d, P.blocks z X ⊆ Brick.free z P.B ∧
          P.sites (z ⁻¹' P.blocks z X) ⊆ ball c (d + reach a m) := by
  intro a m t P M _ L z s f model c mid d room X sub
  obtain ⟨deep,off⟩ := clearance a m t P c mid
  have near (i) (hi : i ∈ P.blocks z X) :
      P.sites (fiber z i) ⊆ ball c (d + reach a m) := by
    obtain ⟨e,⟨w,hw,mem⟩,rfl⟩ := hi
    have close' : far d c w := sub mem
    have inside := deep w (by unfold far within close at close' ⊢; omega)
    intro v hv
    have dist := diameter a m t P L z s f model _ w
      (loc_le_sites (show e ∈ fiber z (z e) from rfl) hw)
      (inside.mono (by omega)) v hv
    change far (d + reach a m) c v
    unfold far within close at dist close' ⊢
    omega
  constructor
  · intro i hi
    apply Set.disjoint_left.mpr
    intro e he hb
    obtain ⟨v,hv⟩ := (located a m t P e).1
    apply off _ (loc_le_sites hb hv)
    have dist : far (d + reach a m) c v := near i hi (loc_le_sites he hv)
    unfold far within close at dist ⊢
    omega
  rw [sites]
  intro v hv
  obtain ⟨e,he,mem⟩ := Set.mem_iUnion₂.mp hv
  exact near (z e) he (loc_le_sites (show e ∈ fiber z (z e) from rfl) mem)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Transferring separation and masks via the overlap of whole pieces -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Mark Block Relations

theorem zeroOverlap :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication QuotientDevice in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E),
      Apart U S T ↔ Grid.overlap U S T = 0 := by
  intro E _ U S T
  constructor
  · intro apart
    have eq : project (center U T) S = project U S := by
      refine le_antisymm (project_mono inf_le_left _) ?_
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,same,zero⟩ := apart x hx
      refine mem_project.mpr ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · exact funext fun i ↦ zero i i.property
      exact funext fun i ↦ same i i.property
    rw [Grid.overlap_zero_iff,← Outside.pin_rank]
    unfold rk
    rw [eq]
  intro zero x hx
  have read : restrictCoords (ZMod 2) S x ∈ project (center U T) S := by
    rw [Grid.project_center_of_overlap zero]
    exact mem_project.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,pins⟩,eq⟩ := mem_project.mp read
  exact ⟨y,hy,fun e he ↦ congrFun eq ⟨e,he⟩,
    fun e he ↦ congrFun (LinearMap.mem_ker.mp pins) ⟨e,he⟩⟩

theorem sameApart :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication QuotientDevice in
    ∀ {E M C : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
      (t : E → C) (s : M → C), Same t s U V →
      ∀ X Y : Set C, Disjoint X Y →
        (Apart U (t ⁻¹' X) (t ⁻¹' Y) ↔ Apart V (s ⁻¹' X) (s ⁻¹' Y)) := by
  intro E M C _ _ U V t s same X Y dis
  rw [zeroOverlap,zeroOverlap,same X Y dis]

private theorem mask_iff_apart {E : Type} (U : Space E) (D A : Set E) :
    Mask U D A ↔ Apart U (D ∩ A) (D ∩ Aᶜ) := by
  constructor
  · intro mask x hx
    obtain ⟨y,hy,eq⟩ := mask x hx
    exact ⟨y,hy,fun e he ↦ (eq e he.1).trans (Set.indicator_of_mem he.2 _),
      fun e he ↦ (eq e he.1).trans (Set.indicator_of_notMem he.2 _)⟩
  intro apart x hx
  obtain ⟨y,hy,same,zero⟩ := apart x hx
  refine ⟨y,hy,?_⟩
  intro e he
  by_cases hit : e ∈ A
  · rw [Set.indicator_of_mem hit,same e ⟨he,hit⟩]
  rw [Set.indicator_of_notMem hit,zero e ⟨he,hit⟩]

theorem sameMask :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication QuotientDevice in
    ∀ {E M C : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
      (t : E → C) (s : M → C), Same t s U V →
      ∀ X Y : Set C, Mask U (t ⁻¹' X) (t ⁻¹' Y) ↔ Mask V (s ⁻¹' X) (s ⁻¹' Y) := by
  intro E M C _ _ U V t s same X Y
  rw [mask_iff_apart,mask_iff_apart]
  exact sameApart U V t s same (X ∩ Y) (X ∩ Yᶜ)
    (Set.disjoint_left.mpr fun _ left right ↦ right.2 left.2)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.Grid.Count

/-! # The whole compression before the star operations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {l : ∀ c : C, ↥(s ⁻¹' {c}) → E} {a : C → Option (Fin 3 → M)} {Z : C → Set E}

theorem Realizes.mem (h : Realizes Y f U) (hx : x ∈ Y) (hit : f x ∈ U.map f) :
    x ∈ U := by
  obtain ⟨y,hy,eq⟩ := hit
  have hsub : x-y ∈ Y ⊓ LinearMap.ker f :=
    ⟨Y.sub_mem hx (h.1 hy),LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  exact (sub_add_cancel x y) ▸ U.add_mem (h.2 hsub) hy

namespace Extraction

theorem combined [Fintype C] (fr : Frame t s Y f) (h : Realizes Y f U)
    (pos : ∀ i, Positions t s Y f i (Z i) (l i) (a i)) :
    Replication.copies (center U (⋃ i, Z i)) (slot l) =
      (U.map f).comap (turn (triples a) univ) := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pins⟩ := Wing.mem_center_iff.mp hx
    refine ⟨x,mem,?_⟩
    symm
    funext j
    let w := x ∘ slot l
    have rel (i : C) : Set.EqOn (decode (a i) w) (f x) (s ⁻¹' {i}) := by
      apply ((pos i).values x (h.1 mem) w).mp
      exact ⟨x,Wing.mem_center_iff.mpr ⟨h.1 mem,fun _ hm ↦ pins _ (Set.mem_iUnion.mpr ⟨i,hm⟩)⟩,
        rfl,funext fun b ↦ congrArg x (slot_eq (l := l) i b).symm⟩
    exact (value pos w (s j) (show j ∈ s ⁻¹' {s j} from rfl)).trans (rel (s j) rfl)
  rintro ⟨y,hy,hv⟩
  have step (i : C) : ∃ x ∈ center Y (Z i), f x = f y ∧
      x ∘ l i = w ∘ Subtype.val := by
    apply ((pos i).values y (h.1 hy) w).mpr
    rw [hv]
    exact (value pos w i).symm
  choose x hx fx lx using step
  let z := fun e ↦ x (t e) e
  obtain ⟨hz,fz⟩ := fr.paste x (fun i ↦ (hx i).1)
  have same : f z = f y := fz.trans (funext fun j ↦ congrFun (fx (s j)) j)
  refine ⟨z,Wing.mem_center_iff.mpr ⟨h.mem hz ⟨y,hy,same.symm⟩,?_⟩,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    have hi' : t e = i := (pos i).pins hi
    exact (Wing.mem_center_iff.mp (hx (t e))).2 e (hi'.symm ▸ hi)
  funext j
  change x (t (slot l j)) (slot l j) = w j
  rw [tag_slot pos]
  exact congrFun (lx (s j)) ⟨j,rfl⟩

end Extraction

open Extraction in
theorem extract_of_positions (getPos : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ c, ∃ P l a, Positions t s Y f c P l a)) :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U →
      ∃ (I : Type) (_ : Fintype I) (r : I → Fin 3 → M) (P : Set E) (l : M → E),
        Apart r Finset.univ ∧ Even (U.map f) r Finset.univ ∧ Injective l ∧ Disjoint P (Set.range l) ∧
        Replication.copies (center U P) l = (U.map f).comap (turn r Finset.univ) := by
  intro E M C _ _ _ t s Y f fr U h
  choose Z l a pos using getPos t s Y f fr
  exact ⟨Chosen a,inferInstance,triples a,⋃ i, Z i,slot l,apart pos,even pos h,
    injective pos,away pos,combined fr h pos⟩

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Compressing all two-input relations does not increase the flag count -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

theorem choosePositions :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ c, ∃ P l a, Positions t s Y f c P l a := by
  intro E M C _ _ _ t s Y f fr c
  obtain ⟨tag,ind,part,within,contained⟩ := componentTags t s Y f fr
  choose x elem inside reads using markWords t s Y f fr
  have has (j : M) : ∃ i, x j i ≠ 0 := Function.ne_iff.mp (elem j).2.1
  choose e he using has
  let h (i : M) := tag (e i)
  have group (j : M) : support (x j) ⊆ tag ⁻¹' {h j} := contained _ (elem j) _ (he j)
  by_cases sep : Set.InjOn h (s ⁻¹' {c})
  · apply Positions.direct
    refine separateSlots Y f (t ⁻¹' {c}) Subtype.val tag (x ∘ Subtype.val) (h ∘ Subtype.val)
      ind (fun i j eq ↦ Subtype.ext (sep i.property j.property eq)) ?_
    intro j
    have sub : support (x j.val) ⊆ t ⁻¹' {c} := by
      have eq : s j.val = c := j.property
      exact fun _ h ↦ Eq.trans (inside _ h) eq
    exact ⟨elem _,reads _,Set.subset_inter sub (group _)⟩
  unfold Set.InjOn at sep
  push Not at sep
  obtain ⟨i,hi,j,hj,eq,ne⟩ := sep
  rcases fr.shape c with sub|⟨a,inj,full,ev⟩
  · exact (ne (sub hi hj)).elim
  have even : ∀ y ∈ Y, parity a (f y) = 0 := fun y hy ↦ ev _ ⟨y,hy,rfl⟩
  let B := tag ⁻¹' {h i}
  have sub : B ⊆ t ⁻¹' {c} := by
    have eq₀ : t (e i) = s i := inside i (he i)
    have eq₁ : s i = c := hi
    rw [← eq₁,← eq₀]
    exact within _
  have ai : i ∈ Set.range a := full.symm ▸ hi
  have aj : j ∈ Set.range a := full.symm ▸ hj
  obtain ⟨p,hp⟩ := ai
  obtain ⟨q,hq⟩ := aj
  have diff : p ≠ q := fun e ↦ ne (hp.symm.trans ((congrArg a e).trans hq))
  apply Positions.fromStar inj full even sub
  apply starSlots t s Y f fr c a inj full even B sub (part (e i)) p q diff
  · rw [hp]
    exact ⟨x i,elem i,reads i,group i⟩
  rw [hq]
  exact ⟨x j,elem j,reads j,by unfold B; rw [eq]; exact group j⟩

theorem extract :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U →
      ∃ (I : Type) (_ : Fintype I) (r : I → Fin 3 → M) (P : Set E) (l : M → E),
        Apart r Finset.univ ∧ Even (U.map f) r Finset.univ ∧ Injective l ∧ Disjoint P (Set.range l) ∧
        Replication.copies (center U P) l = (U.map f).comap (turn r Finset.univ) := extract_of_positions choosePositions

theorem compressionFlags :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → nonregularity (U.map f) ≤ nonregularity U := compressionFlags_of_extract extract

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Reading an internally four-connected minor on its surviving marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem Shape.mono {Z Z' : Space M} {S : Set M} (h : Shape Z S) (sub : Z' ≤ Z) :
    Shape Z' S := by
  rcases h with single | ⟨a,inj,eq,even⟩
  · exact .inl single
  exact .inr ⟨a,inj,eq,fun _ hx ↦ even _ (sub hx)⟩

theorem Frame.slice (fr : Frame t s Y f) (hx : x ∈ center Y P)
    (c : C) (off : ∀ j ∈ s ⁻¹' {c}, f x j = 0) :
    (t ⁻¹' {c}).indicator x ∈ center (Y ⊓ LinearMap.ker f) P := by
  refine Wing.mem_center_iff.mpr ⟨⟨fr.blocks {c} _ hx.1,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [fr.blockMap _ _ hx.1]
    funext j
    by_cases h : j ∈ s ⁻¹' {c}
    · exact (Set.indicator_of_mem h _).trans (off j h)
    exact Set.indicator_of_notMem h _
  intro e he
  by_cases h : e ∈ t ⁻¹' {c}
  · exact (Set.indicator_of_mem h _).trans ((Wing.mem_center_iff.mp hx).2 e he)
  exact Set.indicator_of_notMem h _

theorem Realizes.pin {Q : Set M} (h : Realizes Y f U)
    (eq : (center Y P).map f = center (Y.map f) Q) :
    (center U P).map f = center (U.map f) Q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have mem : x ∈ center Y P := ⟨h.1 hx.1,hx.2⟩
    exact ⟨⟨x,hx.1,rfl⟩,(eq.le (Submodule.mem_map_of_mem mem)).2⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := eq.ge (show z ∈ center (Y.map f) Q from
    ⟨Submodule.map_mono h.1 hz.1,hz.2⟩)
  exact ⟨x,⟨h.mem hx.1 hz.1,hx.2⟩,rfl⟩

theorem Frame.entry [Fintype E] [Fintype M]
    (fr : Frame t s Y f) (h : Realizes Y f U) (loc : LocalMap (t ∘ l) u)
    (zero : privatePart Y f P l ≤ LinearMap.ker u)
    (dis : Distinct ((survive U P l).map u) (t ∘ l)) (i : I) :
    ∃ j, s j = t (l i) ∧ ∀ x ∈ center U P, u (x ∘ l) i = f x j := by
  let a := (LinearMap.proj i).comp (u.comp (Replication.read (ZMod 2) l))
  let c := t (l i)
  have kill (x) (hx : x ∈ center Y P) (off : ∀ j ∈ s ⁻¹' {c}, f x j = 0) :
      a x = 0 := by
    let y := (t ⁻¹' {c}).indicator x
    have mem : y ∘ l ∈ privatePart Y f P l := ⟨_,fr.slice hx c off,rfl⟩
    have outside : u (x ∘ l - y ∘ l) i = 0 := by
      apply loc
      intro b eq
      exact sub_eq_zero.mpr (Set.indicator_of_mem (show l b ∈ t ⁻¹' {c} from eq) x).symm
    rw [map_sub,LinearMap.mem_ker.mp (zero mem),sub_zero] at outside
    exact outside
  have shape := (fr.shape c).mono (Submodule.map_mono (show center Y P ≤ Y from inf_le_left))
  rcases oneReading _ _ _ _ shape kill with all|⟨j,hj,eq⟩
  · obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,ne⟩ := dis.1 i
    exact (ne (all x ⟨h.1 hx.1,hx.2⟩)).elim
  exact ⟨j,hj,fun x hx ↦ eq x ⟨h.1 hx.1,hx.2⟩⟩

theorem readBack :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ {I : Type} [Fintype I] (P : Set E) (l : I → E)
      (u : Bits I →ₗ[ZMod 2] Bits I), LocalMap (t ∘ l) u →
      privatePart Y f P l ≤ LinearMap.ker u → Distinct ((survive U P l).map u) (t ∘ l) →
      ∃ (Q : Set M) (a : I → M), Injective a ∧ Disjoint Q (Set.range a) ∧
        (survive U P l).map u = survive (U.map f) Q a := by
  intro E M C _ _ _ t s Y f fr U h I _ P l u loc zero dis
  choose a tag val using fr.entry h loc zero dis
  obtain ⟨Q,eq⟩ := pinMarks t s Y f fr P
  have marks := h.pin eq
  refine ⟨Q,a,?_,?_,?_⟩
  · intro i j same
    apply dis.2 i j
    · exact (tag i).symm.trans ((congrArg s same).trans (tag j))
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (val i x hx).trans ((congrArg (f x) same).trans (val j x hx).symm)
  · apply Set.disjoint_left.mpr
    rintro _ hit ⟨i,rfl⟩
    obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,ne⟩ := dis.1 i
    have mem := marks.le (Submodule.mem_map_of_mem hx)
    exact ne ((val i x hx).trans ((Wing.mem_center_iff.mp mem).2 _ hit))
  unfold survive
  rw [← marks]
  ext w
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,funext fun i ↦ (val i x hx).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x ∘ l,⟨x,hx,rfl⟩,funext fun i ↦ val i x hx⟩

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Small surviving devices give an expanded minor of the mark space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem Frame.independent_private (fr : Frame t s Y f) (P : Set E) (l : I → E) :
    Clique.Independent (privatePart Y f P l) (t ∘ l) := by
  rintro A _ ⟨x,hx,rfl⟩
  obtain ⟨⟨hy,ker⟩,pins⟩ := Wing.mem_center_iff.mp hx
  refine ⟨(t ⁻¹' A).indicator x,Wing.mem_center_iff.mpr
    ⟨⟨fr.blocks A x hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩,?_⟩
  · rw [fr.blockMap A _ hy,LinearMap.mem_ker.mp ker]
    simp
  · intro e he
    by_cases hit : e ∈ t ⁻¹' A
    · exact (Set.indicator_of_mem hit _).trans (pins e he)
    exact Set.indicator_of_notMem hit _
  funext i
  exact (Set.indicator_comp_right (s := t ⁻¹' A) (g := x) l).symm

theorem smallSurvival :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ {I : Type} [Fintype I] (P : Set E) (l : I → E),
      InternalFour (survive U P l) → (∀ c, ((t ∘ l) ⁻¹' {c}).ncard ≤ 3) →
      regularDistance (survive U P l) ≤ 4 * regularDistance (U.map f) := by
  intro E M C _ _ _ t s Y f fr U h I _ P l four few
  have sub : privatePart Y f P l ≤ survive U P l :=
    Submodule.map_mono (inf_le_inf_right _ h.2)
  obtain ⟨T,_,r,apart,free,ker,loc,dist⟩ := turnSmall _ _ _ four sub
    (fr.independent_private P l) few
  obtain ⟨Q,a,inj,off,eq⟩ := readBack t s Y f fr U h P l _ loc ker dist
  have small := (readMinor (U.map f) Q a inj off).2
  refine (turnDistance _ _ _ apart free).trans (Nat.mul_le_mul_left _ ?_)
  rw [eq]
  exact small

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # The dimension and cost of clipping at a union of blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Module Function
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y U : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

theorem clipped_eq (frame : Frame t s Y f) (real : Realizes Y f U) (A : Set M) (B : Set C) :
    clipped U f (t ⁻¹' B) A =
      (project (U.map f) A).map (keep ((Subtype.val : A → M) ⁻¹' (s ⁻¹' B))) := by
  have eq (x) (hx : x ∈ U) :
      restrictCoords (ZMod 2) A (f (keep (t ⁻¹' B) x)) =
      keep ((Subtype.val : A → M) ⁻¹' (s ⁻¹' B)) (restrictCoords (ZMod 2) A (f x)) := by
    change restrictCoords (ZMod 2) A (f ((t ⁻¹' B).indicator x)) = _
    rw [frame.blockMap B x (real.1 hx)]
    funext i
    exact (Set.indicator_comp_right (s := s ⁻¹' B) (g := f x) (Subtype.val : A → M)).symm
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,(eq x hx).symm⟩
  rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,eq x hx⟩

theorem clipCost :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ (A : Set M) (B : Set C),
      Assigns (U.map f) A (s ⁻¹' B) →
      distance (project (U.map f) A) (clipped U f (t ⁻¹' B) A) ≤ cutOrder (U.map f) A := by
  intro E M C _ _ _ t s Y f frame U real A B assigns
  have sub : sectionSpace (U.map f) A ≤ clipped U f (t ⁻¹' B) A := by
    intro z hz
    obtain ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩ := mem_sectionSpace.mp hz
    have onA : support (f x) ⊆ A :=
      fun i hi ↦ by_contra fun out ↦ hi (congrFun zero ⟨i,out⟩)
    have eq := (Cuts.blocks frame real B hx (assigns.1 _ ⟨x,hx,rfl⟩ onA)).2
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,eq⟩,rfl⟩
  have common := Submodule.finrank_mono (le_inf (sectionSpace_le_project _ _) sub)
  have size : finrank (ZMod 2) (clipped U f (t ⁻¹' B) A) ≤
      finrank (ZMod 2) (project (U.map f) A) := by
    rw [clipped_eq frame real]
    exact Submodule.finrank_map_le _ _
  have order := cutOrder_add_finrank_sectionSpace (U.map f) A
  rw [distance,max_eq_left size]
  omega

theorem finrank_keep [Fintype E] (U : Space E) (D : Set E) :
    finrank (ZMod 2) (U.map (keep D)) = finrank (ZMod 2) (project U D) := by
  have eq : U.map (keep D) = Block.keep U D := by
    ext x
    rw [Wing.mem_keep_iff]
    rfl
  rw [eq,Block.keep,finrank_cutSum,finrank_bot,add_zero]

theorem clipSize :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ (A : Set M) (B : Set C),
      finrank (ZMod 2) (clipped U f (t ⁻¹' B) A) ≤ finrank (ZMod 2) (project U (t ⁻¹' B)) := by
  intro E M C _ _ _ t s Y f _ U _ A B
  unfold clipped
  exact (finrank_project_le _ _).trans
    ((Submodule.finrank_map_le _ _).trans_eq (finrank_keep U _))

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # The nonzero forms carried by two input bits -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Function Relations Module Binary
open scoped Classical

variable {I M C : Type} [Fintype I]

/-- Restriction to the masked input space is faithful on local forms. -/
private theorem count_forms {D : Set I} (two : D.ncard ≤ 2) :
    {a : Form I | ∀ z, a (D.indicator z) = a z}.ncard ≤ 4 := by
  let V := (⊤ : Space I).map (keep D)
  have rank : finrank (ZMod 2) V ≤ 2 := by
    rw [show V = (⊤ : Space I).map (keep D) from rfl,finrank_keep]
    have h := (project (⊤ : Space I) D).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    exact h.trans two
  let L := {a : Form I | ∀ z, a (D.indicator z) = a z}
  let r : L → (V →ₗ[ZMod 2] ZMod 2) := fun a ↦ a.val.comp V.subtype
  have inj : Injective r := by
    intro a b eq
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact (a.property z).symm.trans ((DFunLike.congr_fun eq
      ⟨_,z,Submodule.mem_top,rfl⟩).trans (b.property z))
  let _ := Fintype.ofInjective (fun f : V →ₗ[ZMod 2] ZMod 2 ↦ (f : V → ZMod 2))
    DFunLike.coe_injective
  have bound := Nat.card_le_card_of_injective r inj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),
    Module.finrank_linearMap,Module.finrank_self,mul_one,ZMod.card] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) rank)

theorem inputShape :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {I M C : Type} [Fintype I] [Fintype M] [Fintype C]
      (u : I → C) (s : M → C) (g : M → Form I), (∀ i, (u ⁻¹' {i}).ncard ≤ 2) →
      (∀ j, g j ≠ 0) → (∀ j k, s j = s k → g j = g k → j = k) →
      (∀ j z, g j ((u ⁻¹' {s j}).indicator z) = g j z) →
      ∀ i, Shape (LinearMap.range (LinearMap.pi g)) (s ⁻¹' {i}) ∨ (s ⁻¹' {i}).ncard = 2 := by
  intro I M C _ _ _ u s g two nz sep loc i
  let _ := Fintype.ofInjective (fun a : Form I ↦ (a : Bits I → ZMod 2)) DFunLike.coe_injective
  let S := s ⁻¹' {i}
  let D := u ⁻¹' {i}
  let L := {a : Form I | ∀ z, a (D.indicator z) = a z}
  have inj : Set.InjOn g S := fun j hj k hk eq ↦
    sep j k ((show s j = i from hj).trans (show s k = i from hk).symm) eq
  have live : 0 ∉ g '' S := by
    rintro ⟨j,_,eq⟩
    exact nz j eq
  have local_g (j) (hj : j ∈ S) : g j ∈ L := by
    intro z
    have h := loc j z
    rw [show s j = i from hj] at h
    exact h
  have sub : insert 0 (g '' S) ⊆ L := by
    rintro _ (rfl | ⟨j,hj,rfl⟩)
    · exact fun _ ↦ rfl
    exact local_g j hj
  have card : (insert 0 (g '' S)).ncard = S.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem live,inj.ncard_image]
  have upper : L.ncard ≤ 4 := count_forms (two i)
  have le := Set.ncard_le_ncard sub
  by_cases small : S.ncard ≤ 1
  · exact .inl (.inl (Set.ncard_le_one_iff_subsingleton.mp small))
  by_cases pair : S.ncard = 2
  · exact .inr pair
  have size : S.ncard = 3 := by omega
  have all := Set.eq_of_subset_of_ncard_le sub (by omega)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  let a := Subtype.val ∘ e
  have ran : Set.range a = S := by
    rw [show a = Subtype.val ∘ e from rfl,Set.range_comp,e.surjective.range_eq]
    simp
  have mem (i) : a i ∈ S := (e i).property
  have diff : g (a 0) + g (a 1) ∈ L := by
    intro z
    rw [LinearMap.add_apply,LinearMap.add_apply,local_g _ (mem 0) z,local_g _ (mem 1) z]
  have sum : g (a 0) + g (a 1) = g (a 2) := by
    rcases all.symm.subset diff with zero | ⟨j,hj,eq⟩
    · have same : g (a 0) = g (a 1) := by
        apply LinearMap.ext
        intro z
        exact (by decide : ∀ b c : ZMod 2, b+c = 0 → b = c) _ _ (DFunLike.congr_fun zero z)
      exact absurd (e.injective (Subtype.ext (inj (mem 0) (mem 1) same))) (by decide)
    obtain ⟨k,rfl⟩ := ran.symm.subset hj
    fin_cases k
    · exact (nz (a 1) (add_left_cancel (eq.symm.trans (add_zero _).symm))).elim
    · exact (nz (a 0) (add_right_cancel (eq.symm.trans (zero_add _).symm))).elim
    exact eq.symm
  refine .inl (.inr ⟨a,Subtype.val_injective.comp e.injective,ran,?_⟩)
  rintro _ ⟨z,rfl⟩
  change g (a 0) z + g (a 1) z + g (a 2) z = 0
  rw [← LinearMap.add_apply,sum,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Clipping a shore of small rank or corank -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Module Binary Function Relations
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem keep_rank [Fintype E] (U : Space E) (D : Set E) :
    finrank (ZMod 2) (U.map (keep D)) = finrank (ZMod 2) (project U D) := by
  have eq : U.map (keep D) = Block.keep U D := by
    ext x
    exact Wing.mem_keep_iff.symm
  rw [eq,Block.keep,finrank_cutSum,finrank_bot,add_zero]

/-- The clipped ambient space still allows each set of blocks to vary independently. -/
private theorem clipped_pieces [Fintype M] [Fintype C] (fr : Frame t s Y f)
    (A : Set M) (B : Set C) : Pieces (clipped Y f (t ⁻¹' B) A) := by
  refine ⟨C,inferInstance,s ∘ Subtype.val,?_,?_⟩
  · rintro D _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨_,fr.blocks D x hx,rfl⟩,rfl⟩,?_⟩
    have comm : keep (t ⁻¹' B) ((t ⁻¹' D).indicator x) =
        (t ⁻¹' D).indicator (keep (t ⁻¹' B) x) := by
      funext e
      change (t ⁻¹' B).indicator ((t ⁻¹' D).indicator x) e =
        (t ⁻¹' D).indicator ((t ⁻¹' B).indicator x) e
      by_cases he : t e ∈ D <;> by_cases hb : t e ∈ B <;> simp [he,hb]
    rw [comm,fr.blockMap D (keep (t ⁻¹' B) x) (fr.blocks B x hx)]
    funext i
    by_cases hi : s i.val ∈ D <;> simp [hi]
  intro c
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  have sub : Subtype.val '' ((s ∘ (Subtype.val : A → M)) ⁻¹' {c}) ⊆ s ⁻¹' {c} := by
    rintro _ ⟨i,hi,rfl⟩
    exact hi
  apply (Set.ncard_le_ncard sub).trans
  rcases fr.shape c with small|⟨e,inj,eq,_⟩
  · exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
  rw [← eq,Set.ncard_range_of_injective inj,Nat.card_fin]

theorem clipRank :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ (A : Set M) (B : Set C) b,
      Tight (project U (t ⁻¹' B)) b → Near (clipped U f (t ⁻¹' B) A) b := by
  intro E M C _ _ _ t s Y f fr U real A B b tight
  let D := t ⁻¹' B
  rcases tight with low|high
  · apply Tight.near
    left
    refine (finrank_project_le _ _).trans ((Submodule.finrank_map_le _ _).trans ?_)
    rw [keep_rank]
    exact low
  refine ⟨_,clipped_pieces fr A B,?_⟩
  refine (distance_project_le _ _ A).trans ((distance_map_le _ _ f).trans ?_)
  rw [distance_of_le (Submodule.map_mono real.1),keep_rank,keep_rank]
  have upper := (project Y D).finrank_le
  rw [finrank_pi] at upper
  exact Nat.sub_le_iff_le_add.mpr (upper.trans (high.trans_eq (Nat.add_comm ..)))

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Restoring the marks of one compressed cell -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Module Function Replication
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    {Y U : Space E} {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {b : ℕ}

theorem distance_keep (U : Space E) (A : Set E) :
    distance U (U.map (keep Aᶜ)) ≤ A.ncard := by
  let r := restrictCoords (ZMod 2) A
  have common : U ⊓ LinearMap.ker r ≤ U ⊓ U.map (keep Aᶜ) := by
    rintro x ⟨hx,h⟩
    refine ⟨hx,x,hx,?_⟩
    funext i
    by_cases hi : i ∈ A
    · exact (Set.indicator_of_notMem (show i ∉ Aᶜ from fun out ↦ out hi) x).trans
        (congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩).symm
    exact Set.indicator_of_mem (show i ∈ Aᶜ from hi) x
  have := Submodule.finrank_mono common
  have := finrank_map_add_finrank_inf_ker U r
  have dim := (U.map r).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at dim
  rw [distance,max_eq_left (Submodule.finrank_map_le _ _)]
  omega

omit [Fintype E] [Fintype M] [Fintype C] in
theorem Frame.keep_map (fr : Frame t s Y f) (h : Realizes Y f U) (B : Set C) :
    (U.map f).map (keep (s ⁻¹' B)) = (U.map (keep (t ⁻¹' B))).map f := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,fr.blockMap B x (h.1 hx)⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,(fr.blockMap B x (h.1 hx)).symm⟩

theorem Frame.near_keep (fr : Frame t s Y f) (h : Realizes Y f U) (B : Set C)
    (small : Tight (project U (t ⁻¹' B)) b) :
    Near ((U.map f).map (keep (s ⁻¹' B))) b := by
  let l : M → ↥(Set.univ : Set M) := fun i ↦ ⟨i,trivial⟩
  have inj : Injective l := fun _ _ eq ↦ congrArg Subtype.val eq
  have near := (clipRank t s Y f fr U h Set.univ B b small).copies inj
  have eq : copies (clipped U f (t ⁻¹' B) Set.univ) l =
      (U.map (keep (t ⁻¹' B))).map f := by
    rw [copies,clipped,project,← Submodule.map_comp]
    exact Submodule.map_id _
  rwa [eq,← fr.keep_map h] at near

theorem Frame.near (fr : Frame t s Y f) (h : Realizes Y f U) (small : Tight U b) :
    Near (U.map f) b := by
  have near := fr.near_keep h Set.univ (small.projection _)
  have eq : keep (Set.univ : Set M) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Set.indicator_univ x
  rwa [Set.preimage_univ,eq,Submodule.map_id] at near

theorem shortOutside :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ c b,
        (finrank (ZMod 2) (project U (t ⁻¹' {c})ᶜ) ≤ b →
          finrank (ZMod 2) (U.map f) ≤ b+3) ∧
        (Tight (project U (t ⁻¹' {c})ᶜ) b → Near (U.map f) (b+3)) := by
  intro E M C _ _ _ t s Y f fr U h c b
  have size : (s ⁻¹' {c}).ncard ≤ 3 := by
    rcases fr.shape c with sub|⟨e,inj,eq,_⟩
    · exact (Set.ncard_le_one_iff_subsingleton.mpr sub).trans (by decide)
    rw [← eq,Set.ncard_range_of_injective inj,Nat.card_fin]
  have cost := (distance_keep (U.map f) (s ⁻¹' {c})).trans size
  constructor
  · intro low
    refine (finrank_le_finrank_add_distance _ _).trans (Nat.add_le_add ?_ cost)
    rw [← Set.preimage_compl,fr.keep_map h]
    exact (Submodule.finrank_map_le _ _).trans ((finrank_keep U _).trans_le low)
  intro small
  obtain ⟨R,pieces,dist⟩ := fr.near_keep h {c}ᶜ (b := b) (by convert small using 1 <;> rfl)
  exact ⟨R,pieces,(distance_triangle _ _ _).trans
    ((Nat.add_le_add cost dist).trans_eq (Nat.add_comm ..))⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Majority assignment and the order of a single device -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Module Function Relations
open scoped Classical

namespace Cuts

variable {M : Type} {Z W : Space M} {S A : Set M} {x : Bits M} {e : Fin 3 → M}

theorem vote (sum : parity e x = 0) (sub : support x ⊆ A)
    (i : Fin 3) (hit : x (e i) ≠ 0) : Mark.votes e A := by
  by_contra no
  have zero (j : Fin 3) (out : e j ∈ Aᶜ) : x (e j) = 0 :=
    by_contra fun h ↦ out (sub h)
  unfold parity at sum
  have all : x (e 0) = 0 ∧ x (e 1) = 0 ∧ x (e 2) = 0 := by
    rcases (Mark.Thinning.votes_compl e A).mpr no with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · rw [zero _ a,zero _ b,zero_add,zero_add] at sum
      exact ⟨zero _ a,zero _ b,sum⟩
    · rw [zero _ a,zero _ b,zero_add,add_zero] at sum
      exact ⟨zero _ a,sum,zero _ b⟩
    rw [zero _ a,zero _ b,add_zero,add_zero] at sum
    exact ⟨sum,zero _ a,zero _ b⟩
  apply hit
  fin_cases i
  · exact all.1
  · exact all.2.1
  exact all.2.2

theorem order [Fintype M] (shape : Shape Z S) (le : W ≤ Z) : cutOrder W S ≤ 2 := by
  rcases shape with small|⟨e,inj,rfl,sum⟩
  · apply (cutOrder_le_card W S).trans
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
  apply (cutOrder_le_finrank_project W _).trans
  by_contra! large
  have card : Fintype.card (Set.range e) = 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_range_of_injective inj,Nat.card_fin]
  have full : project W (Set.range e) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have upper := (project W (Set.range e)).finrank_le
    rw [finrank_pi,card] at upper ⊢
    omega
  have one : 1 ∈ project W (Set.range e) := full.symm ▸ Submodule.mem_top
  obtain ⟨x,hx,eq⟩ := mem_project.mp one
  have value (i) : x (e i) = 1 := congrFun eq ⟨e i,i,rfl⟩
  have bad := sum x (le hx)
  rw [parity,value,value,value] at bad
  exact (show (1 : ZMod 2) + 1 + 1 ≠ 0 by decide) bad

end Cuts

theorem majority :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {M C : Type} (s : M → C) (Z : Space M), (∀ i, Shape Z (s ⁻¹' {i})) →
      ∀ A : Set M, ∃ B : Set C, Assigns Z A (s ⁻¹' B) := by
  intro M C s Z shape A
  let B := {c | ∃ z ∈ Z, support z ⊆ A ∧ ∃ i ∈ support z, s i = c}
  refine ⟨B,fun z hz sub i hi ↦ ⟨z,hz,sub,i,hi,rfl⟩,?_⟩
  rintro y hy sy j hj ⟨x,hx,sx,i,hi,eq⟩
  have mem : i ∈ s ⁻¹' {s j} := eq
  have here : j ∈ s ⁻¹' {s j} := rfl
  rcases shape (s j) with small|⟨e,_,range,sum⟩
  · exact sy hj (small mem here ▸ sx hi)
  rw [← range] at mem here
  obtain ⟨a,rfl⟩ := mem
  obtain ⟨b,rfl⟩ := here
  exact (Mark.Thinning.votes_compl e A).mp
    (Cuts.vote (sum _ hy) sy b hj) (Cuts.vote (sum _ hx) sx a hi)

theorem deviceCut :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ i, cutOrder U (t ⁻¹' {i}) ≤ 2 := by
  intro E M C _ _ _ t s Y f frame U real i
  have assigned : Assigns (U.map f) (s ⁻¹' {i}) (s ⁻¹' {i}) :=
    ⟨fun _ _ h ↦ h,fun _ _ h ↦ h⟩
  exact (expandCut t s Y f frame U real _ {i} assigned).trans
    (Cuts.order (frame.shape i) (Submodule.map_mono real.1))

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Moving cut estimates from physical coordinates to marks -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Module
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    {t : E → C} {s : M → C} {Y U : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : ℕ → ℕ}

/-- A majority assignment works for either shore. After replacing the
physical cut order by the larger marked cut order, pay once for clipping. -/
theorem move_cuts (fr : Frame t s Y f) (real : Realizes Y f U) (mono : Monotone g)
    (K : Set E → ℕ → Prop) (L : ∀ {I : Type} [Fintype I], Space I → ℕ → Prop)
    (input : ∀ D, K D (g (cutOrder U D)) ∨ K Dᶜ (g (cutOrder U D)))
    (step : ∀ (A : Set M) (B : Set C) a b d, a ≤ b → K (t ⁻¹' B) a →
      distance (project (U.map f) A) (clipped U f (t ⁻¹' B) A) ≤ d →
      L (project (U.map f) A) (b+d)) :
    OnCuts (@L) (U.map f) (fun w ↦ g w + w) := by
  intro A
  obtain ⟨B,h⟩ := majority s (Y.map f) fr.shape A
  have le : U.map f ≤ Y.map f := Submodule.map_mono real.1
  have assign : Assigns (U.map f) A (s ⁻¹' B) :=
    ⟨fun x hx ↦ h.1 x (le hx),fun x hx ↦ h.2 x (le hx)⟩
  have bound := mono (expandCut t s Y f fr U real A B assign)
  rcases input (t ⁻¹' B) with left | right
  · exact .inl (step A B _ _ _ bound left (clipCost t s Y f fr U real A B assign))
  have rev : Assigns (U.map f) Aᶜ (s ⁻¹' Bᶜ) := by
    rw [Set.preimage_compl]
    exact ⟨assign.2,by rw [compl_compl,compl_compl]; exact assign.1⟩
  have cost := clipCost t s Y f fr U real Aᶜ Bᶜ rev
  rw [cutOrder_compl] at cost
  right
  convert step Aᶜ Bᶜ _ _ _ bound right cost using 1

theorem sizeToRank :
    open Finset Matrix Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ g, Monotone g → Minimum.Controlled U g →
      OnCuts (@Tight) (U.map f) (fun w ↦ g w + w) := by
  intro E M C _ _ _ t s Y f fr U real g mono control
  apply move_cuts fr real mono (fun D a ↦ Nat.card D ≤ a) (@Tight)
    (fun D ↦ min_le_iff.mp (control D))
  intro A B a b d ab small cost
  have rank := (project U (t ⁻¹' B)).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at rank
  have tight : Tight (clipped U f (t ⁻¹' B) A) b :=
    .inl ((clipSize t s Y f fr U real A B).trans (rank.trans (small.trans ab)))
  rw [distance_comm] at cost
  exact tight.edit cost

theorem rankToNear :
    open Finset Matrix Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ g, Monotone g → OnCuts (@Tight) U g →
      OnCuts (fun V b ↦ Near V b) (U.map f) (fun w ↦ g w + w) := by
  intro E M C _ _ _ t s Y f fr U real g mono tight
  apply move_cuts fr real mono (fun D a ↦ Tight (project U D) a) (fun V b ↦ Near V b)
  · intro D
    exact (tight D).imp id fun h ↦ by
      convert h using 1
  intro A B a b d ab h cost
  obtain ⟨R,pieces,dist⟩ := clipRank t s Y f fr U real A B b (h.mono ab)
  exact ⟨R,pieces,(distance_triangle _ _ _).trans ((Nat.add_le_add cost dist).trans_eq
    (Nat.add_comm ..))⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Applying the cell bound after pinning and retaining a thin label set -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Block Relations Replication Function
open scoped Classical

variable {E M C : Type} [Fintype M] {t : E → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem pin_cells (cells : Pair.Cells Y t f) (P : Set E) :
    Pair.Cells (center Y P) t f := by
  refine ⟨?_,fun x hx ↦ cells.2.1 _ hx.1,?_⟩
  · intro T x hx
    refine Wing.mem_center_iff.mpr ⟨cells.1 _ _ hx.1,?_⟩
    intro i hi
    simp [Set.indicator,(Wing.mem_center_iff.mp hx).2 i hi]
  intro c
  obtain ⟨W,size,sub⟩ := cells.2.2 c
  exact ⟨W,size,fun x hx ↦ sub x hx.1⟩

theorem cellTest :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (t : E → C)
      (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Pair.Cells Y t f → ThinTest (Y ⊓ LinearMap.ker f) t 6 := by
  intro E M C _ _ _ t Y f cells I _ P l inj _ four small
  let S := Set.range l
  let e : I ≃ S := Equiv.ofInjective l inj
  let U := center (Y ⊓ LinearMap.ker f) P
  have thin : Pair.SmallCells (project U S) 3 := by
    obtain ⟨g,hg,kill,eq⟩ := Pair.CellMinor.clear (pin_cells cells P) S
    obtain ⟨h,fac⟩ := Pair.CellMinor.factor kill
    have pins : U = center Y P ⊓ LinearMap.ker f := inf_right_comm _ _ _
    refine ⟨C,M,inferInstance,inferInstance,t ∘ Subtype.val,project (center Y P) S,h,
      ?_,Pair.CellMinor.cells_factor hg fac,?_⟩
    · rw [pins,← eq,Pair.CellMinor.factor_project fac]
    intro c
    let A := (t ∘ (Subtype.val : S → E)) ⁻¹' {c}
    have card : Nat.card ↥(e ⁻¹' A) = Nat.card A :=
      Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ A)))
    change Nat.card A ≤ 3
    rw [← card,Nat.card_coe_set_eq]
    exact small c
  have relabel : HasMinor (project U S) (survive (Y ⊓ LinearMap.ker f) P l) := by
    refine ⟨_,_,.refl,e,?_⟩
    rw [copies,project,← Submodule.map_comp]
    rfl
  exact internalTest_hasMinor thin.internalTest relabel four

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Polarity and bounded edits between compression steps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

variable [Fintype E] {g : ℕ → ℕ} {h a : ℕ}

theorem moved_mono (mono : Monotone g) (h : ℕ) : Monotone (moved g h) := by
  intro i j le
  exact Nat.add_le_add_right (Nat.add_le_add (mono (Nat.add_le_add_right le _))
    (Nat.add_le_add_right le _)) _

theorem Polarity.low (p : Polarity U W) (edit : distance W X ≤ h) (S : Set E) :
    cutOrder U S ≤ cutOrder X S + 2*h := by
  have same : cutOrder W S = cutOrder U S := by
    rcases p with rfl | rfl
    · rfl
    exact cutOrder_dual U S
  rw [← same]
  exact (cutOrder_le_add_two_mul_distance W X S).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 edit) _)

theorem Polarity.flags (p : Polarity U W) (edit : distance W X ≤ h)
    (count : nonregularity U ≤ k) : nonregularity X ≤ k+2*h := by
  have same : nonregularity W = nonregularity U := by
    rcases p with rfl | rfl
    · rfl
    exact GroupOptimization.DeltaModularIP.Shared.Flag.dual_eq U
  rw [distance_comm] at edit
  exact (lipschitz X W).trans (Nat.add_le_add (same.trans_le count)
    ((codimSum_le_twice_distance X W).trans (Nat.mul_le_mul_left _ edit)))

theorem Polarity.restore (p : Polarity U W) (edit : distance W X ≤ h)
    (cost : regularDistance X ≤ a) : regularDistance U ≤ h+a := by
  have same : regularDistance W = regularDistance U := by
    rcases p with rfl | rfl
    · rfl
    exact regularDistance_dual U
  exact same.symm.trans_le ((regularDistance_triangle W X).trans (Nat.add_le_add edit cost))

theorem sizeEdit :
    ∀ {E : Type} [Fintype E] (U W V : Space E) (g : ℕ → ℕ) (h : ℕ),
      Monotone g → Minimum.Controlled U g → Polarity U W → distance W V ≤ h →
        Minimum.Controlled V (moved g h) := by
  intro E _ U W V g h mono control p edit S
  exact ((control S).trans (mono (p.low edit S))).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem Polarity.tight (p : Polarity U W) (edit : distance W X ≤ h)
    (mono : Monotone g) (small : Tight (project U S) (g (cutOrder U S))) :
    Tight (project X S) (moved g h (cutOrder X S)) := by
  have low := p.low edit S
  have before : Tight (project W S) (g (cutOrder U S) + cutOrder U S) := by
    rcases p with rfl|rfl
    · exact small.mono (Nat.le_add_right _ _)
    exact small.opposite
  exact (before.edit ((distance_project_le W X S).trans edit)).mono
    (Nat.add_le_add_right (Nat.add_le_add (mono low) low) _)

theorem rankEdit :
    ∀ {E : Type} [Fintype E] (U W V : Space E) (g : ℕ → ℕ) (h : ℕ),
      Monotone g → OnCuts (@Tight) U g → Polarity U W → distance W V ≤ h →
        OnCuts (@Tight) V (moved g h) := by
  intro E _ U W V g h mono control p edit S
  rcases control S with left|right
  · exact .inl (p.tight edit mono left)
  right
  rw [← cutOrder_compl U S] at right
  rw [← cutOrder_compl V S]
  convert p.tight (S := Sᶜ) edit mono (by convert right using 1) using 1

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Following the small side of each cut through two operations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem budget_mono {g : ℕ → ℕ} (mono : Monotone g) (h : ℕ) : Monotone (budget g h) :=
  fun _ _ le ↦ Nat.add_le_add (moved_mono mono h le) le

theorem first :
    ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g →
      ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
        nonregularity U ≤ k → Minimum.Controlled U g → Step U V h →
        nonregularity V ≤ k+2*h ∧ OnCuts (@Tight) V (budget g h) := by
  rintro k h g mono E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,hu,rfl⟩
  exact ⟨(compressionFlags _ _ _ _ fr _ hu).trans (pol.flags dist flags),
    sizeToRank _ _ _ _ fr _ hu _ (moved_mono mono h) (sizeEdit U W Z g h mono cuts pol dist)⟩

theorem second :
    ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g →
      ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
        nonregularity U ≤ k → OnCuts (@Tight) U g → Step U V h →
        nonregularity V ≤ k+2*h ∧ localCuts V (budget g h) := by
  rintro k h g mono E M _ _ U _ flags cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,hu,rfl⟩
  exact ⟨(compressionFlags _ _ _ _ fr _ hu).trans (pol.flags dist flags),
    rankToNear _ _ _ _ fr _ hu _ (moved_mono mono h) (rankEdit U W Z g h mono cuts pol dist)⟩

theorem WideJoin.mono [Fintype E] {a b h : ℕ} (join : WideJoin U h b) (le : a ≤ b) :
    WideJoin U h a := by
  obtain ⟨W,J,S,pol,edit,join,left,right⟩ := join
  exact ⟨W,J,S,pol,edit,join,fun ⟨R,p,cost⟩ ↦ left ⟨R,p,cost.trans le⟩,
    fun ⟨R,p,cost⟩ ↦ right ⟨R,p,cost.trans le⟩⟩

theorem WideJoin.far [Fintype E] {b h : ℕ} (join : WideJoin U h b) : ¬ Near U b := by
  obtain ⟨_,_,S,_,_,_,left,_⟩ := join
  exact fun near ↦ left (near.project S)

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Every detected form only uses inputs in its own block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

theorem Inputs.choose (h : Inputs t u R) (z : Bits I) :
    ∃ v ∈ R, marks E I v = z := by
  change z ∈ R.map (marks E I)
  rw [h.full]
  exact Submodule.mem_top

theorem Inputs.mask (h : Inputs t u R) (A : Set C) {v : Bits (E ⊕ I)} (hv : v ∈ R) :
    ∃ w ∈ R, phys E I w = (t ⁻¹' A).indicator (phys E I v) ∧
      marks E I w = (u ⁻¹' A).indicator (marks E I v) := by
  refine ⟨_,h.blocks A _ hv,?_,?_⟩
  · funext i
    change (Sum.elim t u ⁻¹' A).indicator v (Sum.inl i) = _
    by_cases hi : t i ∈ A <;> simp [hi]
    rfl
  · funext i
    change (Sum.elim t u ⁻¹' A).indicator v (Sum.inr i) = _
    by_cases hi : u i ∈ A <;> simp [hi]
    rfl

theorem localForm :
    ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
      (t : E → C) (u : I → C) (R : Relations.Rel E I), Inputs t u R →
      ∀ i a, Detected R (t ⁻¹' {i}) a → ∀ z : Bits I, a ((u ⁻¹' {i}).indicator z) = a z := by
  rintro E I C _ _ _ t u R h i a ⟨_,P,sub,pins⟩ z
  obtain ⟨v,hv,rfl⟩ := h.choose z
  obtain ⟨w,hw,eq,acts⟩ := h.mask {i} hv
  rw [← acts,← sub_eq_zero,← map_sub,← map_sub,← LinearMap.mem_ker,← pins]
  refine ⟨_,Wing.mem_center_iff.mpr ⟨R.sub_mem hw hv,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  change phys E I (w-v) e = 0
  rw [map_sub,Pi.sub_apply,eq,Set.indicator_of_mem (sub he),sub_self]

theorem Catalog.detected (L : Catalog t R s g) (j : M) :
    Detected R (t ⁻¹' {s j}) (g j) := (L.exactList _ _).mpr ⟨j,rfl,rfl⟩

theorem Catalog.act [Fintype E] [Fintype I] [Fintype C] (L : Catalog t R s g)
    (h : Inputs t u R) (A : Set C) (z : Bits I) :
    LinearMap.pi g ((u ⁻¹' A).indicator z) = (s ⁻¹' A).indicator (LinearMap.pi g z) := by
  funext j
  have loc := localForm _ _ _ h _ _ (L.detected j)
  rw [LinearMap.pi_apply,← loc]
  by_cases eq : s j ∈ A
  · rw [Set.indicator_of_mem (show j ∈ s ⁻¹' A from eq), LinearMap.pi_apply,← loc z]
    congr 1
    funext i
    by_cases hi : u i = s j <;> simp [hi,eq]
  rw [Set.indicator_of_notMem (show j ∉ s ⁻¹' A from eq)]
  have zero : (u ⁻¹' {s j}).indicator ((u ⁻¹' A).indicator z) = 0 := by
    funext i
    by_cases hi : u i = s j <;> simp [hi,eq]
  rw [zero,map_zero]

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Computing an exact list of readings for a product of input relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

theorem recordForms :
    ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
      (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
      Inputs t u R → Catalog t R s g →
      ∃ f : Bits E →ₗ[ZMod 2] Bits M,
        (∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) ∧
        R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R := recordForms_of_parts detection

theorem Inputs.image (h : Inputs t u R)
    (eq : ∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) :
    (R.map (phys E I)).map f = LinearMap.range (LinearMap.pi g) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,(eq v hv).symm⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨v,hv,rfl⟩ := h.choose z
  exact ⟨_,⟨v,hv,rfl⟩,eq v hv⟩

theorem inputList :
    ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
      (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
      Inputs t u R → Catalog t R s g →
      ∃ f : Bits E →ₗ[ZMod 2] Bits M, Listed t s (R.map (phys E I)) f ∧
        (∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) ∧
        R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R := by
  intro E I M C _ _ _ _ t u R s g h L
  obtain ⟨f,eq,ker⟩ := recordForms _ _ _ _ _ h L
  have words : equations (R.map (phys E I)) f = dual (fiberZero R) := by
    rw [equations,ker]
  have give (j : M) {x : Bits E} (read : Gives R x (g j)) :
      Reads (R.map (phys E I)) f x j := by
    rintro _ ⟨v,hv,rfl⟩
    rw [eq _ hv,read _ hv,LinearMap.pi_apply]
  refine ⟨f,⟨?_,?_,?_,?_,?_,?_,?_⟩,eq,ker⟩
  · rintro A _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,val,_⟩ := h.mask A hv
    exact ⟨w,hw,val⟩
  · rintro A _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,val,act⟩ := h.mask A hv
    rw [← val,eq _ hw,eq _ hv,act,L.act h]
  · rw [h.image eq]
    exact inputShape u s g h.two (fun j ↦ (L.detected j).1) L.distinct
      (fun j ↦ localForm t u R h _ _ (L.detected j))
  · intro j
    by_contra! off
    refine (L.detected j).1 (LinearMap.ext fun z ↦ ?_)
    obtain ⟨v,hv,rfl⟩ := h.choose z
    have zero := off _ ⟨v,hv,rfl⟩
    rw [eq _ hv] at zero
    exact zero
  · intro i j tag agree
    refine L.distinct i j tag (LinearMap.ext fun z ↦ ?_)
    obtain ⟨v,hv,rfl⟩ := h.choose z
    have same := agree _ ⟨v,hv,rfl⟩
    rw [eq _ hv] at same
    exact same
  · intro j
    obtain ⟨x,hx,sub,read⟩ := (detection R h.full _ _ (L.detected j).1).mp (L.detected j)
    exact ⟨x,words.symm ▸ hx,sub,give j read⟩
  intro i x hx sub
  rw [words] at hx
  obtain ⟨a,read⟩ := givesForm R h.full x hx.1
  by_cases zero : a = 0
  · left
    rintro _ ⟨v,hv,rfl⟩
    rw [read _ hv,zero,LinearMap.zero_apply]
  obtain ⟨j,tag,rfl⟩ := (L.exactList i _).mp
    ((detection R h.full _ _ zero).mpr ⟨x,hx,sub,read⟩)
  exact Or.inr ⟨j,tag,give j read⟩

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Enumerating the detected forms and expanding a supplied space -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations
open scoped Classical

theorem allForms :
    open Finset Matrix Module Binary Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
      (t : E → C) (R : Relations.Rel E I),
        ∃ (M : Type) (_ : Fintype M) (s : M → C) (g : M → Form I), Catalog t R s g := by
  intro E I C _ _ _ t R
  let _ := Fintype.ofInjective (fun a : Form I ↦ (a : Bits I → ZMod 2)) DFunLike.coe_injective
  let M := {p : C × Form I // Detected R (t ⁻¹' {p.1}) p.2}
  refine ⟨M,inferInstance,fun j ↦ j.val.1,fun j ↦ j.val.2,?_,?_⟩
  · intro i a
    constructor
    · exact fun h ↦ ⟨⟨(i,a),h⟩,rfl,rfl⟩
    rintro ⟨j,rfl,rfl⟩
    exact j.property
  exact fun j k hs hg ↦ Subtype.ext (Prod.ext hs hg)

theorem expandForms :
    open Finset Matrix Module Binary Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
      (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
      Inputs t u R → Catalog t R s g → ∀ Q : Space I,
      feed R ((Q.map (LinearMap.pi g)).comap (LinearMap.pi g)) = feed R Q ∧
      Compression (feed R Q) (Q.map (LinearMap.pi g)) := by
  intro E I M C _ _ _ _ t u R s g h L Q
  obtain ⟨f,eq,ker⟩ := recordForms t u R s g h L
  have same : feed R ((Q.map (LinearMap.pi g)).comap (LinearMap.pi g)) = feed R Q := by
    apply le_antisymm
    · rintro _ ⟨v,⟨hv,hg⟩,rfl⟩
      obtain ⟨z,hz,agree⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp
        (Submodule.mem_comap.mp hg))
      obtain ⟨w,hw,rfl⟩ := h.choose z
      have diff : phys E I (v - w) ∈ fiberZero R := by
        rw [← ker]
        refine ⟨⟨_,R.sub_mem hv hw,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
        rw [map_sub,map_sub,eq v hv,eq w hw,agree,sub_self]
      obtain ⟨x,⟨hx,zero⟩,val⟩ := diff
      refine ⟨x+w,⟨R.add_mem hx hw,Submodule.mem_comap.mpr ?_⟩,?_⟩
      · rwa [map_add,LinearMap.mem_ker.mp zero,zero_add]
      rw [map_add,val,map_sub,sub_add_cancel]
    rintro _ ⟨v,⟨hv,hq⟩,rfl⟩
    exact ⟨v,⟨hv,Submodule.mem_comap.mpr (Submodule.mem_comap.mpr
      ⟨_,Submodule.mem_comap.mp hq,rfl⟩)⟩,rfl⟩
  refine ⟨same,I,C,inferInstance,inferInstance,t,u,R,s,g,h,L,?_,same.symm⟩
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Ordinary labels as independent identity devices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations
open scoped Classical

namespace Ordinary

variable {E : Type}

def graph (E : Type) : Relations.Rel E E :=
  LinearMap.ker (phys E E - marks E E)

theorem mem {v : Bits (E ⊕ E)} :
    v ∈ graph E ↔ phys E E v = marks E E v := by
  rw [graph,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

theorem inputs : Inputs id id (graph E) := by
  refine ⟨?_,eq_top_iff.mpr ?_,?_⟩
  · intro A v hv
    apply mem.mpr
    funext i
    have eq : v (.inl i) = v (.inr i) := congrFun (mem.mp hv) i
    change ((Sum.elim id id) ⁻¹' A).indicator v (.inl i) =
      ((Sum.elim id id) ⁻¹' A).indicator v (.inr i)
    by_cases hi : i ∈ A <;> simp [hi,eq]
  · exact fun z _ ↦ ⟨Sum.elim z z,mem.mpr rfl,rfl⟩
  intro i
  simp

theorem pinned (P : Set E) (z : Bits E) :
    z ∈ attainable (graph E) P ↔ ∀ i ∈ P, z i = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩ i hi
    obtain ⟨hv,off⟩ := Wing.mem_center_iff.mp hv
    rw [← mem.mp hv]
    exact off _ ⟨i,hi,rfl⟩
  intro off
  refine ⟨Sum.elim z z,Wing.mem_center_iff.mpr ⟨mem.mpr rfl,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact off _ hi

/-- A nonzero binary functional killed by a singleton pin is the
coordinate functional at that singleton. -/
theorem coordinate {a : Form E} {i : E} (ne : a ≠ 0)
    (off : ∀ z : Bits E, z i = 0 → a z = 0) : LinearMap.proj i = a := by
  obtain ⟨w,nw⟩ : ∃ w, a w ≠ 0 := by
    by_contra! all
    exact ne (LinearMap.ext all)
  have live : w i ≠ 0 := fun zero ↦ nw (off w zero)
  have same := (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y)
  apply LinearMap.ext
  intro z
  change z i = a z
  by_cases zero : z i = 0
  · exact zero.trans (off z zero).symm
  have h := off (z-w) (by rw [Pi.sub_apply,same _ _ zero live,sub_self])
  rw [map_sub,sub_eq_zero] at h
  exact (same _ _ zero nw).trans h.symm

theorem catalog : Catalog id (graph E) id LinearMap.proj := by
  refine ⟨fun i a ↦ ?_,fun _ _ eq _ ↦ eq⟩
  constructor
  · rintro ⟨ne,P,sub,eq⟩
    refine ⟨i,rfl,coordinate ne fun z hz ↦ ?_⟩
    apply LinearMap.mem_ker.mp
    rw [← eq,pinned]
    intro j hj
    rwa [show j = i from sub hj]
  rintro ⟨j,rfl,rfl⟩
  refine ⟨?_,{j},Set.Subset.rfl,?_⟩
  · intro zero
    exact one_ne_zero (α := ZMod 2) (DFunLike.congr_fun zero (1 : Bits E))
  ext z
  rw [pinned,LinearMap.mem_ker]
  simp

end Ordinary

theorem ordinary :
    open Finset Matrix Module Binary Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E : Type} [Fintype E] (U : Space E), Compression U U := by
  intro E inst U
  refine ⟨E,E,inst,inst,id,id,Ordinary.graph E,id,LinearMap.proj,
    Ordinary.inputs,Ordinary.catalog,fun z _ ↦ ⟨z,rfl⟩,?_⟩
  apply le_antisymm
  · exact fun z hz ↦ ⟨Sum.elim z z,⟨Ordinary.mem.mpr rfl,hz⟩,rfl⟩
  rintro _ ⟨v,⟨hv,hu⟩,rfl⟩
  rw [Ordinary.mem.mp hv]
  exact hu

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Fully linked sets near products on small blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations
open scoped Classical

/-- Any union of whole blocks has identical projection and supported section. -/
theorem Product.zero_order {E C : Type} [Fintype E] {U : Space E} {t : E → C}
    (ind : Clique.Independent U t) (A : Set C) : cutOrder U (t ⁻¹' A) = 0 := by
  apply (cutOrder_eq_zero_iff _ _).mpr
  refine le_antisymm (sectionSpace_le_project _ _) ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hx
  exact mem_sectionSpace.mpr ⟨_,ind A y hy,
    funext fun i ↦ Set.indicator_of_notMem i.property y,
    funext fun i ↦ Set.indicator_of_mem i.property y⟩

/-- A larger fully linked set would force high order even at a cut
balancing the terminals by whole blocks. -/
theorem productWidth :
    open Finset Matrix Module Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (b : ℕ), Near U b → branchWidth U ≤ 6*b + 9 := by
  rintro E _ U b ⟨V,⟨C,_,t,ind,small⟩,dist⟩
  by_contra! high
  obtain ⟨T,size,linked⟩ := Grid.manyTerminals U (6*b+9) (by omega) high
  have marked : Pair.Marked t T 3 := by
    intro c
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard Set.inter_subset_right).trans (small c)
  obtain ⟨A,left,right⟩ := Pair.balance t T 3 marked (by omega)
  have bound := (linked (t ⁻¹' A)).trans (cutOrder_le_add_two_mul_distance U V _)
  rw [Product.zero_order ind,Set.sdiff_eq] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Rank after one compression and width after two -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Module Relations
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

theorem firstRank :
    open Finset Matrix Function Cap Saturation in
    open Block in
    ∀ h (g : ℕ → ℕ), Monotone g →
      ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
        Minimum.Controlled U g → Step U V h → ∀ S : Set M,
        min (finrank (ZMod 2) (project V S)) (finrank (ZMod 2) (project V Sᶜ)) ≤
          budget g h (cutOrder V S) := by
  rintro h g mono E M _ _ U _ cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,hu,rfl⟩ S
  have control := sizeEdit U W Z g h mono cuts pol dist
  have ranks : OnCuts (fun V b ↦ finrank (ZMod 2) V ≤ b) (Z.map f) (budget g h) := by
    apply move_cuts fr hu (moved_mono mono h) (fun D a ↦ Nat.card D ≤ a)
      (fun V b ↦ finrank (ZMod 2) V ≤ b) (fun D ↦ min_le_iff.mp (control D))
    intro A B a b d ab small cost
    have rank := (project Z (t ⁻¹' B)).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card] at rank
    have low := (clipSize t s Y f fr Z hu A B).trans (rank.trans (small.trans ab))
    exact (finrank_le_finrank_add_distance _ _).trans (Nat.add_le_add low cost)
  exact min_le_iff.mpr (ranks S)

theorem secondWidth :
    open Finset Matrix Function Cap Saturation in
    open Block in
    ∀ h (g : ℕ → ℕ), Monotone g →
      ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
        (U : Space E) (V : Space M) (W : Space I),
        Minimum.Controlled U g → Step U V h → Step V W h → ∀ S : Set I,
        min (branchWidth (project W S)) (branchWidth (project W Sᶜ)) ≤
          6 * budget (budget g h) h (cutOrder W S) + 9 := by
  intro h g mono E M I _ _ _ U V W cuts step₁ step₂ S
  have ranks : OnCuts (@Tight) V (budget g h) := by
    intro A
    exact (min_le_iff.mp (firstRank h g mono U V cuts step₁ A)).imp Or.inl Or.inl
  have near := (second (nonregularity V) h _ (budget_mono mono h) V W le_rfl ranks step₂).2 S
  exact min_le_iff.mpr (near.imp (productWidth _ _) (productWidth _ _))

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Recovering independent blocks from coloured equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Matrix Binary Function
open scoped Classical

private theorem dot_block {E C : Type} [Fintype E] {t : E → C} {i : C}
    {x : Bits E} (sub : support x ⊆ t ⁻¹' {i}) (A : Set C) (y : Bits E) :
    x ⬝ᵥ (t ⁻¹' A).indicator y = if i ∈ A then x ⬝ᵥ y else 0 := by
  have eq (e) (ne : x e ≠ 0) : t e = i := sub ne
  by_cases hit : i ∈ A
  · rw [ite_eq_left hit]
    apply Finset.sum_congr rfl
    intro e _
    by_cases zero : x e = 0
    · rw [zero,zero_mul,zero_mul]
    simp [eq e zero,hit]
  rw [ite_eq_right hit]
  apply Finset.sum_eq_zero
  intro e _
  by_cases zero : x e = 0
  · rw [zero,zero_mul]
  simp [eq e zero,hit]

theorem colourBlocks :
    open Finset Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Colour s Y f t → Clique.Independent (Y.map f) s →
        Clique.Independent Y t ∧
        ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y) := by
  intro E M C _ _ _ t s Y f colour ind
  suffices both : ∀ A : Set C, ∀ y ∈ Y, (t ⁻¹' A).indicator y ∈ Y ∧
      f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y) from
    ⟨fun A y hy ↦ (both A y hy).1,fun A y hy ↦ (both A y hy).2⟩
  intro A y hy
  obtain ⟨v,hv,eq⟩ := ind A _ (show f y ∈ Y.map f from ⟨y,hy,rfl⟩)
  let z := (t ⁻¹' A).indicator y
  have ann : equations Y f ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) (z-v)) := by
    refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
    intro x hx
    apply LinearMap.mem_ker.mpr
    change (z-v) ⬝ᵥ x = 0
    rw [dotProduct_comm,dotProduct_sub,sub_eq_zero]
    obtain ⟨⟨i,sub⟩,zero|⟨j,read,hit⟩⟩ := colour x hx
    · rw [dot_block sub A y,zero y hy,zero v hv,ite_self]
    rw [dot_block hit A y,read y hy,read v hv,eq]
    simp [Set.indicator]
  have diff : z - v ∈ Y ⊓ LinearMap.ker f := by
    rw [← dual_dual (Y ⊓ LinearMap.ker f)]
    apply mem_dual.mpr
    intro x hx
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (ann hx)
  have same := LinearMap.mem_ker.mp diff.2
  rw [map_sub,sub_eq_zero] at same
  have mem : z ∈ Y := by simpa using Y.add_mem diff.1 hv
  exact ⟨mem,same.trans eq⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Splitting every two-mark block without changing any readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem splitFrame :
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s Y f → ∃ t' : E → C × Option M, Frame t' (split s) Y f := splitFrame_of_parts colourWords splitImage colourBlocks

end GroupOptimization.DeltaModularIP.Shared.Device

end

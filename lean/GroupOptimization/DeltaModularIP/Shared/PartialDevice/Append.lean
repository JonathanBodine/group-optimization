import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Align
import GroupOptimization.DeltaModularIP.Shared.Trace.Cost
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Aligning the retained coordinates in both polarities -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Binary Relations Replication
open scoped Classical

variable {E I F : Type}

theorem dual_copies_equiv [Fintype E] [Fintype F] (Z : Space F) (e : E ≃ F) :
    dual (copies Z e) = copies (dual Z) e := by
  have dot (x y : Bits F) : read (ZMod 2) e x ⬝ᵥ read (ZMod 2) e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · intro hz
    have eq : read (ZMod 2) e (z ∘ e.symm) = z := funext fun i ↦ congrArg z (e.symm_apply_apply i)
    refine ⟨_,mem_dual.mpr ?_,eq⟩
    intro x hx
    rw [← dot,eq]
    exact mem_dual.mp hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (dot x y).trans (mem_dual.mp hy x hx)

private theorem embed_mem (U : Space E) (S : Set E) (x : Bits S) :
    embed S x ∈ U ↔ x ∈ sectionSpace U S := by
  rw [mem_sectionSpace]
  constructor
  · intro h
    exact ⟨embed S x,h,funext fun i ↦ dite_eq_right (show i.val ∉ S from i.property),
      funext fun i ↦ dite_eq_left i.property⟩
  rintro ⟨y,hy,zero,rfl⟩
  suffices embed S (restrictCoords (ZMod 2) S y) = y by rwa [this]
  funext i
  by_cases hi : i ∈ S
  · exact dite_eq_left hi
  exact (dite_eq_right hi).trans (congrFun zero ⟨i,hi⟩).symm

/-- Testing a word supported entirely on the right uses exactly the
right coordinates of the dual space. -/
private theorem right_mem [Fintype E] [Fintype I] (T : Relations.Rel I E) (x : Bits E) :
    Sum.elim (0 : Bits I) x ∈ T ↔ x ∈ dual ((dual T).map (marks I E)) := by
  have dot (y : Bits (I ⊕ E)) : y ⬝ᵥ Sum.elim (0 : Bits I) x = marks I E y ⬝ᵥ x := by
    rw [dotProduct,Fintype.sum_sum_type]
    change phys I E y ⬝ᵥ 0 + marks I E y ⬝ᵥ x = _
    rw [dotProduct_zero,zero_add]
  conv_lhs => rw [← dual_dual T]
  constructor
  · intro h
    apply mem_dual.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (dot y).symm.trans (mem_dual.mp h y hy)
  intro h
  exact mem_dual.mpr fun y hy ↦ (dot y).trans (mem_dual.mp h _ ⟨y,hy,rfl⟩)

theorem align :
    open Finset Matrix Module Function Cap Saturation in
    open Block Device BlockWidth in
    ∀ {E I F : Type} [Fintype E] [Fintype I] [Fintype F]
      (U : Space E) (S : Set E) (Z : Space F) (j : S → F) (e : I ⊕ ↥S ≃ F),
      (∀ x, e (.inr x) = j x) →
        (Shares U S (copies Z e) ↔ Agrees U Z (Subtype.val : S → E) j) := by
  intro E I F _ _ _ U S Z j e agree
  have proj (W : Space F) : (copies W e).map (marks I S) = copies W j := by
    change copies (copies W e) Sum.inr = _
    rw [copies_comp,show e ∘ Sum.inr = j from funext agree]
  have sections : (∀ x : Bits S, Sum.elim (0 : Bits I) x ∈ copies Z e ↔ embed S x ∈ U) ↔
      project (dual U) S = copies (dual Z) j := by
    simp only [right_mem,dual_copies_equiv,proj,embed_mem]
    have eq : dual (project (dual U) S) = sectionSpace U S := by rw [dual_project,dual_dual]
    rw [← eq]
    constructor
    · intro h
      simpa using congrArg dual (SetLike.ext fun x ↦ (h x).symm)
    intro h x
    rw [h]
  rw [Shares,proj,sections,eq_comm (a := copies Z j)]
  rfl

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

/-! # Restricting a device frame to whole blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Binary Relations Block Device BlockWidth

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

theorem narrow_apply (fr : Frame t s Y f) (X : Set C) {x : Bits E} (hx : x ∈ Y) :
    narrow t s X f (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      restrictCoords (ZMod 2) (s ⁻¹' X) (f x) := by
  have back : embed (t ⁻¹' X) (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      (t ⁻¹' X).indicator x := by
    funext i
    by_cases hi : i ∈ t ⁻¹' X <;> simp [embed,restrictCoords,Set.indicator,hi]
  rw [narrow,LinearMap.comp_apply,LinearMap.comp_apply,back,fr.blockMap X x hx]
  exact funext fun j ↦ Set.indicator_of_mem j.property _

private theorem narrow_image (fr : Frame t s Y f) (X : Set C) {A : Space E} (sub : A ≤ Y) :
    (project A (t ⁻¹' X)).map (narrow t s X f) = project (A.map f) (s ⁻¹' X) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,(narrow_apply fr X (sub hx)).symm⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,narrow_apply fr X (sub hx)⟩

private theorem restrict_pins (Y : Space E) {P S : Set E} (sub : P ⊆ S) :
    center (project Y S) (Subtype.val ⁻¹' P) = project (center Y P) S := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨x,hx,rfl⟩,off⟩ := Wing.mem_center_iff.mp hz
    exact ⟨x,Wing.mem_center_iff.mpr ⟨hx,fun i hi ↦ off ⟨i,sub hi⟩ hi⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  exact Wing.mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,fun i hi ↦ off i hi⟩

private theorem restrict_mask (t : E → C) (X A : Set C) (x : Bits E) :
    (within t X ⁻¹' A).indicator (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      restrictCoords (ZMod 2) (t ⁻¹' X) ((t ⁻¹' A).indicator x) := by
  funext i
  by_cases hi : t i.val ∈ A <;> simp [Set.indicator,within,restrictCoords,hi]

theorem subframe :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ X : Set C,
        Frame (within t X) (within s X) (project Y (t ⁻¹' X)) (narrow t s X f) := by
  intro E M C _ _ _ t s Y f fr X
  constructor
  · rintro A _ ⟨x,hx,rfl⟩
    exact ⟨_,fr.blocks A x hx,(restrict_mask t X A x).symm⟩
  · rintro A _ ⟨x,hx,rfl⟩
    rw [restrict_mask,narrow_apply fr X (fr.blocks A x hx),fr.blockMap A x hx,
      narrow_apply fr X hx,restrict_mask]
  · rw [narrow_image fr X le_rfl]
    exact withinCells _ _ _ fr.shape
  · intro j
    obtain ⟨x,hx,live⟩ := fr.live j
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [narrow_apply fr X hx]
    exact live
  · intro i j same agree
    apply Subtype.ext
    apply fr.distinct _ _ same
    intro x hx
    have eq := agree _ ⟨x,hx,rfl⟩
    rw [narrow_apply fr X hx] at eq
    exact eq
  intro j
  obtain ⟨P,sub,eq⟩ := fr.expose j
  have inside : P ⊆ t ⁻¹' X := by
    intro i hi
    change t i ∈ X
    rw [show t i = s j from sub hi]
    exact j.property
  have one : (Subtype.val : ↥(s ⁻¹' X) → M) ⁻¹' {j.val} = {j} := by
    ext i
    exact Subtype.val_inj
  refine ⟨Subtype.val ⁻¹' P,fun _ h ↦ sub h,?_⟩
  rw [restrict_pins Y inside,narrow_image fr X (show center Y P ≤ Y from inf_le_left),
    eq,narrow_image fr X le_rfl,← one,restrict_pins _ (Set.singleton_subset_iff.mpr j.property)]

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

/-! # Adjoining freely varying singleton labels to a device frame -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Binary Relations Device Block
open scoped Classical

variable {E M C I : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

/-- A pin set exposing an old mark still exposes it after adjoining
ordinary labels. A replacement word keeps the ordinary entries fixed. -/
private theorem expose_right (I : Type) {j : M} {P : Set E}
    (eq : (center Y P).map f = center (Y.map f) {j}) :
    (center (directSum ⊤ Y) (Sum.inr '' P)).map (plus I f) =
      center ((directSum ⊤ Y).map (plus I f)) {Sum.inr j} := by
  ext z
  rw [Wing.mem_center_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
    have hit : f (marks I E x) ∈ (center Y P).map f := by
      refine ⟨_,Wing.mem_center_iff.mpr ⟨mem.2,?_⟩,rfl⟩
      exact fun i hi ↦ zero _ ⟨i,hi,rfl⟩
    rw [eq] at hit
    refine ⟨⟨x,mem,rfl⟩,?_⟩
    rintro _ rfl
    exact (Wing.mem_center_iff.mp hit).2 j rfl
  rintro ⟨⟨x,hx,rfl⟩,zero⟩
  have hit : f (marks I E x) ∈ center (Y.map f) {j} := by
    refine Wing.mem_center_iff.mpr ⟨⟨_,hx.2,rfl⟩,?_⟩
    rintro _ rfl
    exact zero _ rfl
  rw [← eq] at hit
  obtain ⟨y,hy,same⟩ := hit
  obtain ⟨mem,pins⟩ := Wing.mem_center_iff.mp hy
  refine ⟨Sum.elim (phys I E x) y,Wing.mem_center_iff.mpr ⟨⟨Submodule.mem_top,mem⟩,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pins i hi
  funext k
  cases k with
  | inl => rfl
  | inr m => exact congrFun same m

private theorem shape_right (I : Type) {c : C} (shape : Shape (Y.map f) (s ⁻¹' {c})) :
    Shape ((directSum ⊤ Y).map (plus I f)) (Sum.map (id : I → I) s ⁻¹' {Sum.inr c}) := by
  rcases shape with small|⟨e,inj,range,zero⟩
  · left
    rintro (i|i) hi (j|j) hj <;> simp at hi hj
    exact congrArg Sum.inr (small hi hj)
  refine .inr ⟨Sum.inr ∘ e,Sum.inr_injective.comp inj,?_,?_⟩
  · rw [Set.range_comp,range]
    ext (i|i) <;> simp
  rintro _ ⟨x,hx,rfl⟩
  exact zero _ ⟨marks I E x,hx.2,rfl⟩

private theorem right_part (t : E → C) (A : Set (I ⊕ C)) (x : Bits (I ⊕ E)) :
    marks I E ((Sum.map id t ⁻¹' A).indicator x) =
      (t ⁻¹' (Sum.inr ⁻¹' A)).indicator (marks I E x) := by
  funext i
  exact (Set.indicator_comp_right (s := Sum.map id t ⁻¹' A) (g := x) Sum.inr).symm

theorem append :
    open Finset Matrix Module Function Cap Saturation in
    open Replication BlockWidth in
    ∀ {E M C I : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype I]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f →
        Frame (Sum.map (id : I → I) t) (Sum.map (id : I → I) s)
          (directSum ⊤ Y) (plus I f) := by
  intro E M C I _ _ _ _ t s Y f fr
  constructor
  · intro A x hx
    refine ⟨Submodule.mem_top,?_⟩
    change marks I E _ ∈ Y
    rw [right_part]
    exact fr.blocks _ _ hx.2
  · intro A x hx
    funext j
    cases j with
    | inl i =>
      by_cases hi : Sum.inl i ∈ A <;> simp [plus,phys,Replication.read,hi]
    | inr j =>
      change f (marks I E _) j = marks I M ((Sum.map id s ⁻¹' A).indicator (plus I f x)) j
      rw [right_part,right_part]
      exact congrFun (fr.blockMap (Sum.inr ⁻¹' A) (marks I E x) hx.2) j
  · rintro (i|c)
    · left
      rintro (j|j) hj (k|k) hk <;> simp at hj hk
      exact congrArg Sum.inl (hj.trans hk.symm)
    exact shape_right I (fr.shape c)
  · rintro (i|j)
    · exact ⟨Sum.elim (1 : Bits I) (0 : Bits E),⟨Submodule.mem_top,Y.zero_mem⟩,one_ne_zero⟩
    obtain ⟨y,hy,nz⟩ := fr.live j
    exact ⟨Sum.elim (0 : Bits I) y,⟨Submodule.mem_top,hy⟩,nz⟩
  · rintro (i|i) (j|j) eq same <;> simp at eq
    · exact congrArg Sum.inl eq
    exact congrArg Sum.inr (fr.distinct _ _ eq fun y hy ↦
      same (Sum.elim (0 : Bits I) y) ⟨Submodule.mem_top,hy⟩)
  rintro (i|j)
  · refine ⟨{Sum.inl i},Set.singleton_subset_iff.mpr rfl,?_⟩
    ext z
    rw [Wing.mem_center_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
      refine ⟨⟨x,mem,rfl⟩,?_⟩
      rintro _ rfl
      exact zero _ rfl
    rintro ⟨⟨x,hx,rfl⟩,zero⟩
    refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩
    rintro _ rfl
    exact zero _ rfl
  obtain ⟨P,sub,eq⟩ := fr.expose j
  refine ⟨Sum.inr '' P,?_,expose_right I eq⟩
  rintro _ ⟨i,hi,rfl⟩
  exact congrArg Sum.inr (show t i = s j from sub hi)

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

/-! # Cut order and controlled sizes on a retained set of labels -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Binary Module Relations Replication
open scoped Classical

private theorem order_sum {E : Type} [Fintype E] (U : Space E) (A : Set E) :
    cutOrder U A + A.ncard =
      finrank (ZMod 2) (project U A) + finrank (ZMod 2) (project (dual U) A) := by
  have primal := cutOrder_add_finrank U A
  have other := finrank_project_dual_add_finrank U A
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at other
  omega

theorem keepsOrder :
    open Finset Matrix Function Cap Saturation in
    open Block Device BlockWidth in
    ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (Z : Space F) (i : E → F)
      (S : Set E), Injective i → Keeps U Z i S → ∀ A ⊆ S,
        cutOrder U A = cutOrder Z (i '' A) := by
  intro E F _ _ U Z i S inj keep A sub
  let j : A → S := fun x ↦ ⟨x.val,sub x.property⟩
  have rank (V : Space E) (Y : Space F)
      (eq : copies V (Subtype.val : S → E) = copies Y (i ∘ Subtype.val)) :
      finrank (ZMod 2) (project V A) = finrank (ZMod 2) (project Y (i '' A)) := by
    have image : i '' A = Set.range ((i ∘ (Subtype.val : S → E)) ∘ j) := by
      ext x
      exact ⟨fun ⟨a,ha,h⟩ ↦ ⟨⟨a,ha⟩,h⟩,fun ⟨a,h⟩ ↦ ⟨a.val,a.property,h⟩⟩
    rw [image,Trace.finrank_project_range,← copies_comp,← eq,copies_comp]
    rfl
  apply Nat.add_right_cancel (m := A.ncard)
  rw [order_sum,rank _ _ keep.1,rank _ _ keep.2,← order_sum,Set.ncard_image_of_injective _ inj]

theorem size :
    open Finset Matrix Function Cap Saturation in
    open Block Device BlockWidth in
    ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (V W Z : Space F) (i : E → F)
      (S : Set E) (g : ℕ → ℕ) (h k : ℕ), Injective i → Keeps U Z i S → Polarity V W →
      distance W Z ≤ h → Monotone g → Minimum.Controlled V g → ∀ A ⊆ S,
      cutOrder U A ≤ k → g (k+2*h) < Aᶜ.ncard → A.ncard ≤ g (k+2*h) := by
  intro E F _ _ U V W Z i S g h k inj keep pol near mono control A sub cut big
  have bound : cutOrder V (i '' A) ≤ k + 2*h := by
    have same : cutOrder V (i '' A) = cutOrder W (i '' A) := by
      rcases pol with rfl | rfl
      · rfl
      exact (cutOrder_dual V _).symm
    rw [same]
    exact (cutOrder_le_add_two_mul_distance W Z _).trans
      (Nat.add_le_add ((keepsOrder U Z i S inj keep A sub).symm.trans_le cut)
        (Nat.mul_le_mul_left _ near))
  have limit := (control (i '' A)).trans (mono bound)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ inj] at limit
  have off : i '' Aᶜ ⊆ (i '' A)ᶜ := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,same⟩
    exact ha (inj same ▸ hb)
  have lower := Set.ncard_le_ncard off
  rw [Set.ncard_image_of_injective _ inj] at lower
  exact (min_le_iff.mp limit).resolve_right (big.trans_le lower).not_ge

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

/-! # Relabelling the physical coordinates of a device -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Relations Device Replication Block
open scoped Classical

private theorem center_relabel {E F : Type} (Y : Space E) (e : F ≃ E) (P : Set E) :
    center (copies Y e) (e ⁻¹' P) = copies (center Y P) e := by
  ext x
  rw [Wing.mem_center_iff]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,zero⟩
    refine ⟨y,Wing.mem_center_iff.mpr ⟨hy,?_⟩,rfl⟩
    intro i hi
    obtain ⟨k,rfl⟩ := e.surjective i
    exact zero k hi
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  exact ⟨⟨y,mem,rfl⟩,fun k hk ↦ zero (e k) hk⟩

theorem changeLabels :
    open Finset Matrix Module Binary Function Cap Saturation in
    open BlockWidth in
    ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ e : F ≃ E,
        Frame (t ∘ e) s (copies Y e) (f.comp (read (ZMod 2) e.symm)) := by
  intro E M C F _ _ _ _ t s Y f fr e
  let g := f.comp (read (ZMod 2) e.symm)
  have value (y : Bits E) : g (read (ZMod 2) e y) = f y := by
    exact congrArg f (funext fun i ↦ congrArg y (e.apply_symm_apply i))
  have image (U : Space E) : (copies U e).map g = U.map f := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(value y).symm⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,value y⟩
  have keep (A : Set C) (y : Bits E) :
      ((t ∘ e) ⁻¹' A).indicator (read (ZMod 2) e y) =
        read (ZMod 2) e ((t ⁻¹' A).indicator y) := by
    funext k
    simp [Set.indicator]
  change Frame (t ∘ e) s (copies Y e) g
  constructor
  · rintro A _ ⟨y,hy,rfl⟩
    exact ⟨_,fr.blocks A y hy,(keep A y).symm⟩
  · rintro A _ ⟨y,hy,rfl⟩
    rw [keep,value,value,fr.blockMap A y hy]
  · rw [image]
    exact fr.shape
  · intro j
    obtain ⟨y,hy,live⟩ := fr.live j
    exact ⟨_,⟨y,hy,rfl⟩,by rw [value]; exact live⟩
  · intro i j same agree
    apply fr.distinct i j same
    intro y hy
    rw [← value y]
    exact agree _ ⟨y,hy,rfl⟩
  intro j
  obtain ⟨P,sub,eq⟩ := fr.expose j
  refine ⟨e ⁻¹' P,fun _ hi ↦ sub hi,?_⟩
  rw [center_relabel,image,image,eq]

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

/-! # Transporting a device step back to its original physical labels -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Device Replication

theorem moveStep :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block BlockWidth in
    ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (U W Z : Space F) (h : ℕ) (e : E ≃ F), Frame t s Y f → Polarity U W →
        distance W Z ≤ h → Realizes Y f (copies Z e) → Step U ((copies Z e).map f) h := by
  intro E M C F _ _ _ _ t s Y f U W Z h e fr pol near realizes
  refine ⟨C,inferInstance,t ∘ e.symm,s,copies Y e.symm,W,Z,f.comp (read (ZMod 2) e),
    changeLabels t s Y f fr e.symm,pol,near,⟨?_,?_⟩,?_⟩
  · have back : copies (copies Z e) e.symm = Z := copies_leftInverse Z e.apply_symm_apply
    exact back.ge.trans (Submodule.map_mono realizes.1)
  · rintro x ⟨hx,zero⟩
    have mem : read (ZMod 2) e x ∈ copies (copies Y e.symm) e := ⟨x,hx,rfl⟩
    rw [copies_leftInverse Y e.symm_apply_apply] at mem
    obtain ⟨z,hz,eq⟩ := realizes.2 ⟨mem,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp zero)⟩
    exact (read_injective e.surjective eq) ▸ hz
  rw [Submodule.map_comp]
  rfl

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

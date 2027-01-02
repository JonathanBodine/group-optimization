import GroupOptimization.DeltaModularIP.Shared.Device.SplitImage
import GroupOptimization.DeltaModularIP.Shared.Focus.ContactsWire
import GroupOptimization.DeltaModularIP.Shared.Grid.Thinning

/-! # The quotient of a projection by its supported section as a two-input device -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

abbrev Two := Relations.Bits (Fin 2)

def Presents (U : Space E) (S : Set E) (a : Two →ₗ[ZMod 2] Bits S) :=
  ∀ x, x ∈ project U S ↔ ∃ b : Two, x - a b ∈ sectionSpace U S

def product (U : Space E) (t : E → C) : Space E :=
  ⨅ c : C, (project U (fiber t c)).comap (restrictCoords (ZMod 2) (fiber t c))

abbrev Slots (t : E → C) := ∀ c, Two →ₗ[ZMod 2] Bits (fiber t c)

def pair (E C : Type) (c : C) :=
  (read (ZMod 2) (Prod.mk c)).comp (marks E (C × Fin 2))

def relation (U : Space E) (t : E → C) (a : Slots t) : Relations.Rel E (C × Fin 2) :=
  ⨅ c : C, (sectionSpace U (fiber t c)).comap
    ((restrictCoords (ZMod 2) (fiber t c)).comp (phys E (C × Fin 2)) -
      (a c).comp (pair E C c))

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Exposing all nonzero readings of the quotient on each block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def spanInput (R : Relations.Rel E I) (U : Space E) :=
  (R ⊓ U.comap (phys E I)).map (marks E I)

structure Shows [Fintype E] (U : Space E) (t : E → C) (s : M → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  list : Listed t s (product U t) f
  zero : product U t ⊓ LinearMap.ker f = pieces U t
  realized : Compression U (U.map f)

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Transfer of rank and independence on unions of whole blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

open Mark Grid

def Same (t : E → C) (s : M → C) (U : Space E) (Z : Space M) :=
  ∀ A B : Set C, Disjoint A B →
    overlap U (t ⁻¹' A) (t ⁻¹' B) = overlap Z (s ⁻¹' A) (s ⁻¹' B)

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Connected components of the dual of the private sections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def Clean [Fintype E] (U : Space E) (t : E → C) :=
  ∀ e, Clique.Component (dual (pieces U t)) (fiber t (t e))

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Reading the quotient coordinates from a graphic list -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Relations Replication Focus Device

theorem le_product {E C : Type} (U : Space E) (t : E → C) : U ≤ product U t := by
  intro x hx
  rw [product,Submodule.mem_iInf]
  exact fun _ ↦ ⟨x,hx,rfl⟩

private theorem read_graph {I M : Type} {X : Space I} (h : Clique.Graphical X)
    (l : M → I) : Clique.Graphical (copies X l) := by
  obtain ⟨V,inst,a,b,rfl⟩ := h
  refine ⟨V,inst,a ∘ l,b ∘ l,?_⟩
  rw [copies,← LinearMap.range_comp]
  rfl

theorem graph :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Shows U t s f → Clique.Graphical (U.map (tests (dual (pieces U t)))) →
        Clique.Graphical (U.map f) := by
  intro E M C _ _ _ U t s f showList graphic
  let A := dual (pieces U t)
  have witness (j : M) : ∃ i : ListIndex A, ∀ y ∈ U, Focus.tests A y i = f y j := by
    obtain ⟨x,hx,_,reading⟩ := showList.list.witness j
    rw [equations,showList.zero] at hx
    exact ⟨⟨x,hx⟩,fun y hy ↦ reading y (le_product U t hy)⟩
  choose l eq using witness
  have same : U.map f = copies (U.map (Focus.tests A)) l := by
    rw [copies,← Submodule.map_comp]
    have agree (y) (hy : y ∈ U) :
        (read (ZMod 2) l).comp (Focus.tests A) y = f y :=
      funext fun j ↦ eq j y hy
    exact le_antisymm (by rintro _ ⟨y,hy,rfl⟩; exact ⟨y,hy,agree y hy⟩)
      (by rintro _ ⟨y,hy,rfl⟩; exact ⟨y,hy,(agree y hy).symm⟩)
  rw [same]
  exact read_graph graphic l

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # Independent input pairs and the product of the physical projections -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Relations Block
open scoped Classical

variable {E C : Type} {U : Space E} {t : E → C} {a : Slots t}

private theorem localCondition {w : Bits (E ⊕ C × Fin 2)} :
    w ∈ relation U t a ↔ ∀ c, (fun i : fiber t c ↦ w (.inl i.val)) -
        a c (fun j ↦ w (.inr (c,j))) ∈ sectionSpace U (fiber t c) := by
  rw [relation,Submodule.mem_iInf]
  rfl

theorem full :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Focus Device in
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (a : Slots t),
      Inputs t Prod.fst (relation U t a) := by
  intro E C _ _ U t a
  constructor
  · intro S w hw
    let z := ((Sum.elim t (Prod.fst : C × Fin 2 → C)) ⁻¹' S).indicator w
    apply localCondition.mpr
    intro c
    have left : (fun i : fiber t c ↦ z (.inl i.val)) =
        if c ∈ S then (fun i : fiber t c ↦ w (.inl i.val)) else 0 := by
      funext i
      have eq : t i.val = c := i.property
      by_cases h : c ∈ S <;> simp [z,eq,h]
    have right : (fun j : Fin 2 ↦ z (.inr (c,j))) =
        if c ∈ S then (fun j : Fin 2 ↦ w (.inr (c,j))) else 0 := by
      funext j
      by_cases h : c ∈ S <;> simp [z,h]
    rw [left,right]
    split
    · exact localCondition.mp hw c
    simp
  · apply top_unique
    intro y _
    let x : Bits E := fun i ↦ a (t i) (fun j ↦ y (t i,j)) ⟨i,rfl⟩
    refine ⟨Sum.elim x y,localCondition.mpr ?_,rfl⟩
    intro c
    have eq : (fun i : fiber t c ↦ x i.val) = a c (fun j ↦ y (c,j)) := by
      funext i
      obtain ⟨i,hi⟩ := i
      change t i = c at hi
      subst c
      rfl
    change (fun i : fiber t c ↦ x i.val) - a c (fun j ↦ y (c,j)) ∈ _
    rw [eq,sub_self]
    exact Submodule.zero_mem _
  intro c
  have eq : (Prod.fst : C × Fin 2 → C) ⁻¹' {c} = Set.range (Prod.mk c : Fin 2 → C × Fin 2) := by
    ext ⟨i,j⟩
    simp [eq_comm]
  rw [eq]
  simpa using Set.ncard_image_le (s := Set.univ) (f := (Prod.mk c : Fin 2 → C × Fin 2))

theorem image :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Focus Device in
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (a : Slots t),
      (∀ c, Presents U (fiber t c) (a c)) →
      (relation U t a).map (phys E (C × Fin 2)) = product U t := by
  intro E C _ _ U t a presents
  ext x
  rw [product,Submodule.mem_iInf]
  constructor
  · rintro ⟨w,hw,rfl⟩ c
    exact (presents c _).mpr ⟨_,localCondition.mp hw c⟩
  intro hx
  choose b hb using fun c ↦ (presents c _).mp (hx c)
  exact ⟨Sum.elim x (fun p ↦ b p.1 p.2),localCondition.mpr hb,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # Two input bits suffice for a shore of cut order at most two -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Module Relations Replication
open scoped Classical

/-- A small space can be parameterized by two bits, ignoring unused inputs. -/
private theorem two_bits {I : Type} [Fintype I] (D : Space I)
    (le : finrank (ZMod 2) D ≤ 2) :
    ∃ a : Two →ₗ[ZMod 2] Bits I, LinearMap.range a = D := by
  let e := (Module.finBasis (ZMod 2) D).equivFun
  let f := Fin.castLE le
  have inj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin 2 ↦ i.val) h)
  let p := read (ZMod 2) f
  have onto : Function.Surjective p := by
    intro x
    exact ⟨Function.extend f x 0,funext fun i ↦ inj.extend_apply x 0 i⟩
  refine ⟨D.subtype.comp (e.symm.toLinearMap.comp p),?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (e.symm (p x)).property
  intro y hy
  obtain ⟨x,hx⟩ := onto (e ⟨y,hy⟩)
  exact ⟨x,congrArg Subtype.val ((congrArg e.symm hx).trans (e.symm_apply_apply _))⟩

theorem localTwo :
    open Finset Matrix Function Cap Saturation in
    open Block Focus Device in
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E), cutOrder U S ≤ 2 →
      ∃ a, Presents U S a := by
  intro E _ U S small
  let P := sectionSpace U S
  let Y := project U S
  have sub : P ≤ Y := sectionSpace_le_project U S
  obtain ⟨W,compl⟩ := Submodule.exists_isCompl P
  let D := W ⊓ Y
  have total : P ⊔ D = Y := by
    refine le_antisymm (sup_le sub inf_le_right) ?_
    intro x hx
    have mem : x ∈ P ⊔ W := compl.sup_eq_top.ge Submodule.mem_top
    obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp mem
    exact Submodule.mem_sup.mpr ⟨p,hp,w,⟨hw,(Y.add_mem_iff_right (sub hp)).mp hx⟩,rfl⟩
  have zero : P ⊓ D = ⊥ := (compl.disjoint.mono_right inf_le_left).eq_bot
  have dim : finrank (ZMod 2) D ≤ 2 := by
    have rank := Submodule.finrank_sup_add_finrank_inf_eq P D
    rw [total,zero,finrank_bot,add_zero] at rank
    have order : cutOrder U S + finrank (ZMod 2) P = finrank (ZMod 2) Y :=
      cutOrder_add_finrank_sectionSpace U S
    omega
  obtain ⟨a,ha⟩ := two_bits D dim
  refine ⟨a,fun x ↦ ?_⟩
  change x ∈ Y ↔ ∃ b, x - a b ∈ P
  rw [← total,← ha,Submodule.mem_sup]
  constructor
  · rintro ⟨p,hp,_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,by simpa using hp⟩
  rintro ⟨b,hb⟩
  exact ⟨_,hb,_,⟨b,rfl⟩,sub_add_cancel _ _⟩

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # Inheritance of cut order when private sections are unchanged -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Relations Block Focus Replication
open scoped Classical

/-- A word supported on a single fiber is already private. -/
private theorem private_word {E C : Type} (U : Space E) (t : E → C) (c : C)
    (x : Bits E) (hx : x ∈ U) (zero : restrictCoords (ZMod 2) (fiber t c)ᶜ x = 0) :
    x ∈ pieces U t := by
  have off (i : E) (ne : t i ≠ c) : x i = 0 := congrFun zero ⟨i,ne⟩
  intro A
  by_cases h : c ∈ A
  · suffices (t ⁻¹' A).indicator x = x by rwa [this]
    funext i
    by_cases hi : t i = c
    · exact Set.indicator_of_mem (show i ∈ t ⁻¹' A by simp [hi,h]) x
    simp [Set.indicator,off i hi]
  suffices (t ⁻¹' A).indicator x = 0 by rw [this]; exact U.zero_mem
  funext i
  by_cases hi : t i = c
  · exact Set.indicator_of_notMem (show i ∉ t ⁻¹' A from fun m ↦ h (hi ▸ m)) x
  simp [Set.indicator,off i hi]

/-- Restricting the parent block to the child maps both the projection
and its supported section onto the corresponding spaces on the child. -/
theorem inherited :
    open Finset Matrix Module Function Cap Saturation in
    open Device in
    ∀ {E C I : Type} [Fintype E] (U : Space E) (t : E → C) (p : E → I),
      Clique.Refines p t → pieces U p = pieces U t →
      ∀ e, cutOrder U (fiber p (p e)) ≤ cutOrder U (fiber t (t e)) := by
  intro E C I _ U t p ref same e
  let S := fiber p (p e)
  let T := fiber t (t e)
  have sub : S ⊆ T := fun i hi ↦ ref i e hi
  let f := read (ZMod 2) (Set.inclusion sub)
  have proj : (project U T).map f = project U S := by
    rw [project,project,← Submodule.map_comp]
    rfl
  have sec : (sectionSpace U T).map f = sectionSpace U S := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hz
      have priv : x ∈ pieces U p := same.ge (private_word U t (t e) x hx zero)
      refine mem_sectionSpace.mpr ⟨S.indicator x,priv {p e},?_,?_⟩
      · exact funext fun i ↦ Set.indicator_of_notMem i.property x
      exact funext fun i ↦ Set.indicator_of_mem i.property x
    intro hy
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
    refine ⟨_,mem_sectionSpace.mpr ⟨x,hx,?_,rfl⟩,rfl⟩
    exact funext fun i ↦ congrFun zero ⟨i,fun h ↦ i.property (sub h)⟩
  have bound := distance_map_le (sectionSpace U T) (project U T) f
  rw [sec,proj,← cutOrder_eq_distance,← cutOrder_eq_distance] at bound
  exact bound

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

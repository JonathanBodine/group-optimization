import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Align

/-! # Interior potentials and translation-invariant readings at the boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

def Visible (U : Space E) (i : J → E) (a b : J → V) (B : Set V) :=
  copies U i = LinearMap.range (cuts a b) ∧
  ∀ u : Bits V, (∀ v ∈ B, u v = 0) →
    ∃ x ∈ U, x ∘ i = cuts a b u ∧ ∀ e ∉ Set.range i, x e = 0

def Reads (U : Space E) (i : J → E) (a b : J → V) (B : Set V) :=
  ∃ (r : Bits V →ₗ[ZMod 2] Bits E) (K : Space E),
    U = LinearMap.range r ⊔ K ∧ (∀ u, r u ∘ i = cuts a b u) ∧ (∀ x ∈ K, x ∘ i = 0) ∧
    ∀ (u : Bits V) (c : ZMod 2), (∀ v ∈ B, u v = c) → ∀ e ∉ Set.range i, r u e = 0

def ground (U : Space E) (i : J → E) (a b : J → V) (D : Set V) :=
  U ⊓ ((Block.center ⊤ D).map (cuts a b)).comap (read (ZMod 2) i)

end GroupOptimization.DeltaModularIP.Shared.Compass

end

/-! # Choosing linear lifts with translation-invariant exterior readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Compass

open Relations Replication Clique

variable {E J V : Type}

private theorem lift_read (U : Space E) (i : J → E) :
    ∃ L : Bits J →ₗ[ZMod 2] Bits E, (∀ y, L y ∈ U) ∧
      ∀ y ∈ copies U i, read (ZMod 2) i (L y) = y := by
  let f := (read (ZMod 2) i).comp U.subtype
  obtain ⟨p,right⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q,extn⟩ := p.exists_extend
  refine ⟨U.subtype.comp q,fun y ↦ (q y).property,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  let v : U := ⟨x,hx⟩
  change f (q (f v)) = f v
  have eq : q (f v) = p (f.rangeRestrict v) := DFunLike.congr_fun extn (f.rangeRestrict v)
  rw [eq]
  exact congrArg Subtype.val (DFunLike.congr_fun right (f.rangeRestrict v))

private theorem translate {U : Space E} {i : J → E} {a b : J → V} {B : Set V}
    (vis : Visible U i a b B) (u : Bits V) (c : ZMod 2) (hc : ∀ v ∈ B, u v = c) :
    ∃ x ∈ U, x ∘ i = cuts a b u ∧ ∀ e ∉ Set.range i, x e = 0 := by
  have same : cuts a b (fun v ↦ u v - c) = cuts a b u := by
    funext j
    change (u (a j) - c) + (u (b j) - c) = u (a j) + u (b j)
    exact (by decide : ∀ x y z : ZMod 2, (x-z)+(y-z) = x+y) _ _ _
  rw [← same]
  exact vis.2 _ fun v hv ↦ sub_eq_zero.mpr (hc v hv)

private theorem build {U : Space E} {i : J → E} {a b : J → V} {B : Set V}
    (vis : Visible U i a b B) : Reads U i a b B := by
  let K := U ⊓ LinearMap.ker (read (ZMod 2) i)
  let j : ↥((Set.range i)ᶜ : Set E) → E := Subtype.val
  obtain ⟨p,mem,right⟩ := lift_read U i
  obtain ⟨q,ker,outer⟩ := lift_read K j
  let L := p.comp (cuts a b)
  have val (u) : read (ZMod 2) i (L u) = cuts a b u := by
    apply right
    rw [vis.1]
    exact ⟨u,rfl⟩
  /- Remove the exterior readings that can already be supplied by the kernel. -/
  let r := L - q.comp ((read (ZMod 2) j).comp L)
  have inside (u) : r u ∈ U := U.sub_mem (mem _) (ker _).1
  have act (u) : read (ZMod 2) i (r u) = cuts a b u := by
    change read (ZMod 2) i (L u - q (read (ZMod 2) j (L u))) = _
    rw [map_sub,val,LinearMap.mem_ker.mp (ker _).2,sub_zero]
  refine ⟨r,K,?_,act,fun x hx ↦ LinearMap.mem_ker.mp hx.2,?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨u,eq⟩ := vis.1.le (show read (ZMod 2) i x ∈ copies U i from ⟨x,hx,rfl⟩)
      exact Submodule.mem_sup.mpr ⟨r u,⟨u,rfl⟩,x - r u,
        ⟨U.sub_mem hx (inside u),LinearMap.mem_ker.mpr (by rw [map_sub,act,eq,sub_self])⟩,
        add_sub_cancel _ _⟩
    refine sup_le ?_ inf_le_left
    rintro _ ⟨u,rfl⟩
    exact inside u
  intro u c hc e he
  obtain ⟨x,hx,hit,off⟩ := translate vis u c hc
  have hit' : read (ZMod 2) i x = cuts a b u := hit
  have diff : L u - x ∈ K := ⟨U.sub_mem (mem _) hx,
    LinearMap.mem_ker.mpr (by rw [map_sub,val,hit',sub_self])⟩
  have eq : read (ZMod 2) j (L u) ∈ copies K j := by
    have zero : read (ZMod 2) j x = 0 := funext fun d ↦ off _ d.property
    exact ⟨_,diff,by rw [map_sub,zero,sub_zero]⟩
  exact sub_eq_zero.mpr (congrFun (outer _ eq).symm ⟨e,he⟩)

theorem readings :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open PartialDevice in
    ∀ {E J V : Type} [Fintype E] [Fintype J] [Fintype V]
      (U : Space E) (i : J → E) (a b : J → V) (B : Set V),
      Visible U i a b B ↔ Reads U i a b B := by
  intro E J V _ _ _ U i a b B
  refine ⟨build,?_⟩
  rintro ⟨r,K,rfl,act,zero,off⟩
  constructor
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨_,⟨u,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
      have z : read (ZMod 2) i y = 0 := zero y hy
      exact ⟨u,by rw [map_add,z,add_zero]; exact (act u).symm⟩
    rintro _ ⟨u,rfl⟩
    exact ⟨r u,Submodule.mem_sup_left ⟨u,rfl⟩,act u⟩
  intro u hu
  exact ⟨r u,Submodule.mem_sup_left ⟨u,rfl⟩,act u,off u 0 hu⟩

end GroupOptimization.DeltaModularIP.Shared.Compass

/-! # Grounding deleted vertices and retaining all edges at the interior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

def vertex (A : Set V) (v : V) : Option A :=
  if h : v ∈ A then some ⟨v,h⟩ else none

def boundary (A P : Set V) : Set (Option A) :=
  {none} ∪ some '' ((Subtype.val : A → V) ⁻¹' P)

structure Region (a b : M → V) (X : Set M) (j : J → X) (A P D : Set V) : Prop where
  simple : Injective j
  separate : Disjoint A D
  perimeter : P ⊆ A
  left : ∀ k, a (j k) ∈ A ∪ D
  right : ∀ k, b (j k) ∈ A ∪ D
  inside : ∀ m, a m ∈ A \ P ∨ b m ∈ A \ P → ∃ k, (j k).val = m

def point (A : Set V) (a : M → V) {X : Set M} (j : J → X) :=
  fun k ↦ vertex A (a (j k))

def atEdge (I : Type) {X : Set M} (j : J → X) : J → I ⊕ ↥X := Sum.inr ∘ j

def reduced (T : Relations.Rel I X) (a b : M → V) (D : Set V) :=
  ground T Sum.inr (a ∘ Subtype.val) (b ∘ Subtype.val) D

end GroupOptimization.DeltaModularIP.Shared.Compass

end

/-! # The cost of setting a set of vertex potentials to zero -/

namespace GroupOptimization.DeltaModularIP.Shared.Compass

open Binary Relations Replication Clique Module
open scoped Classical

theorem groundCost :
    open Finset Matrix Function Cap Saturation in
    open PartialDevice in
    ∀ {E J V : Type} [Fintype E] [Fintype J] [Fintype V]
      (U : Space E) (i : J → E) (a b : J → V) (D : Set V),
      copies U i ≤ LinearMap.range (cuts a b) → distance U (ground U i a b D) ≤ D.ncard := by
  intro E J V _ _ _ U i a b D sub
  have cost : distance (Block.center (⊤ : Space V) D) ⊤ ≤ D.ncard := by
    rw [distance_of_le le_top,Block.center,
      ← finrank_map_add_finrank_inf_ker (⊤ : Space V) (restrictCoords (ZMod 2) D),
      Nat.add_sub_cancel]
    apply (Submodule.finrank_le _).trans
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have le : U ≤ (LinearMap.range (cuts a b)).comap (read (ZMod 2) i) :=
    fun x hx ↦ sub ⟨x,hx,rfl⟩
  have image := (distance_map_le _ _ (cuts a b)).trans cost
  rw [Submodule.map_top] at image
  have pull := (Mark.distance_comap (read (ZMod 2) i) _ _).trans image
  have bound := (distance_inf_le _ _ U).trans pull
  rw [inf_eq_right.mpr le,inf_comm,distance_comm] at bound
  exact bound

end GroupOptimization.DeltaModularIP.Shared.Compass

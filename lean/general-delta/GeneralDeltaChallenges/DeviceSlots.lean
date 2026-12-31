import GeneralDeltaChallenges.DeviceFrame
import GeneralDeltaChallenges.CliquePlane

/-! # Finding the original marked columns or a free star -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

def equations [Fintype E] (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  dual (Y ⊓ LinearMap.ker f)

def Reads [Fintype E] (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (x : Bits E) (j : M) := ∀ y ∈ Y, x ⬝ᵥ y = f y j

def MarkWords : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ j, ∃ x, Pair.Elementary (equations Y f) x ∧
      support x ⊆ t ⁻¹' {s j} ∧ Reads Y f x j

variable {I : Type}

/-- On D, the proposed word is zero except at the selected slots. -/
def Slots [Fintype E] [Fintype I] (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (B : Set E) (a : I → M) (op : Bits I →ₗ[ZMod 2] Bits I) :=
  ∃ D ⊆ B, ∃ l : I → E, Injective l ∧ Set.range l ⊆ D ∧
    ∀ y ∈ Y, ∀ w : Bits I,
      (∀ x ∈ equations Y f, support x ⊆ D → x ⬝ᵥ y = (x ∘ l) ⬝ᵥ w) ↔ op w = f y ∘ a

def SeparateSlots : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype I] (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (B : Set E) (a : I → M)
    (tag : E → E) (x : I → Bits E) (h : I → E),
    Clique.Independent (equations Y f) tag → Injective h →
    (∀ i, Pair.Elementary (equations Y f) (x i) ∧ Reads Y f (x i) (a i) ∧
      support (x i) ⊆ B ∩ tag ⁻¹' {h i}) →
    Slots Y f B a LinearMap.id

def StarSlots : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ (c : C) (a : Fin 3 → M), Injective a → Set.range a = s ⁻¹' {c} →
    (∀ y ∈ Y, parity a (f y) = 0) →
    ∀ B ⊆ t ⁻¹' {c}, Clique.Component (equations Y f) B →
    ∀ i j, i ≠ j → (∃ x, Pair.Elementary (equations Y f) x ∧ Reads Y f x (a i) ∧
      support x ⊆ B) → (∃ x, Pair.Elementary (equations Y f) x ∧ Reads Y f x (a j) ∧
      support x ⊆ B) → Slots Y f B a (omitOne id)

def ComponentTags : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∃ tag : E → E, Clique.Independent (equations Y f) tag ∧
      (∀ e, Clique.Component (equations Y f) (tag ⁻¹' {tag e})) ∧
      (∀ e, tag ⁻¹' {tag e} ⊆ t ⁻¹' {t e}) ∧
      ∀ x, Pair.Elementary (equations Y f) x → ∀ e ∈ support x, support x ⊆ tag ⁻¹' {tag e}

end GroupOptimization.GeneralDeltaIP.Device

import GeneralDeltaChallenges.DeviceSlots
import GeneralDeltaChallenges.DeviceSteps

/-! # Splitting two independent readings with no exposed sum -/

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
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

/-- The words in the annihilator of the zero fiber give the complete
list of nonzero exposed readings. Two live readings may occur together. -/
structure Listed [Fintype E] (t : E → C) (s : M → C) (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  blocks : Clique.Independent Y t
  blockMap : ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y)
  shape : ∀ i, Shape (Y.map f) (s ⁻¹' {i}) ∨ (s ⁻¹' {i}).ncard = 2
  live : ∀ j, ∃ y ∈ Y, f y j ≠ 0
  distinct : ∀ i j, s i = s j → (∀ y ∈ Y, f y i = f y j) → i = j
  witness : ∀ j, ∃ x, Pair.Elementary (equations Y f) x ∧
    support x ⊆ t ⁻¹' {s j} ∧ Reads Y f x j
  account : ∀ i x, Pair.Elementary (equations Y f) x → support x ⊆ t ⁻¹' {i} →
    (∀ y ∈ Y, x ⬝ᵥ y = 0) ∨ ∃ j ∈ s ⁻¹' {i}, Reads Y f x j

def split (s : M → C) (j : M) : C × Option M :=
  (s j, if (s ⁻¹' {s j}).ncard = 2 then some j else none)

def Colour [Fintype E] (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (t : E → C) :=
  ∀ x, Pair.Elementary (equations Y f) x →
    (∃ i, support x ⊆ t ⁻¹' {i}) ∧
    ((∀ y ∈ Y, x ⬝ᵥ y = 0) ∨ ∃ j, Reads Y f x j ∧ support x ⊆ t ⁻¹' {s j})

def ColourWords : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Listed t s Y f → ∃ t' : E → C × Option M, Colour (split s) Y f t'

def SplitImage : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Listed t s Y f → Clique.Independent (Y.map f) (split s) ∧
      ∀ i, Shape (Y.map f) (split s ⁻¹' {i})

def ColourBlocks : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Colour s Y f t → Clique.Independent (Y.map f) s →
      Clique.Independent Y t ∧
      ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y)

def ExposeWord : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (j : M) (x : Bits E),
    Pair.Elementary (equations Y f) x → Reads Y f x j →
      (center Y (support x)).map f = center (Y.map f) {j}

def SplitFrame : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Listed t s Y f → ∃ t' : E → C × Option M, Frame t' (split s) Y f

end GroupOptimization.GeneralDeltaIP.Device

import GeneralDeltaChallenges.DeviceTurns
import GeneralDeltaChallenges.CliqueParents

/-! # Normal form for simultaneous compression by at most two inputs -/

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

/-- The exposed directions in a block are empty, a singleton, or a
triangle. A pair of independent directions with no exposed sum is
represented by two separate blocks. -/
def Shape (Z : Space M) (S : Set M) :=
  S.Subsingleton ∨ ∃ e : Fin 3 → M, Injective e ∧ Set.range e = S ∧ ∀ z ∈ Z, parity e z = 0

/-- A product of local relations with freely varying private coordinates.
The projection onto physical words is Y, and f records its marks. -/
structure Frame (t : E → C) (s : M → C) (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  blocks : Clique.Independent Y t
  blockMap : ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y)
  shape : ∀ i, Shape (Y.map f) (s ⁻¹' {i})
  live : ∀ j, ∃ y ∈ Y, f y j ≠ 0
  distinct : ∀ i j, s i = s j → (∀ y ∈ Y, f y i = f y j) → i = j
  expose : ∀ j, ∃ P ⊆ t ⁻¹' {s j}, (center Y P).map f = center (Y.map f) {j}

def Realizes (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (U : Space E) :=
  U ≤ Y ∧ Y ⊓ LinearMap.ker f ≤ U

def OneReading : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (S : Set M) (a : Bits E →ₗ[ZMod 2] ZMod 2),
    Shape (Y.map f) S → (∀ x ∈ Y, (∀ j ∈ S, f x j = 0) → a x = 0) →
    (∀ x ∈ Y, a x = 0) ∨ ∃ j ∈ S, ∀ x ∈ Y, a x = f x j

def PinMarks : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ P, ∃ Q, (center Y P).map f = center (Y.map f) Q

def DeviceCut : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ i, cutOrder U (t ⁻¹' {i}) ≤ 2

def Assigns (Z : Space M) (A S : Set M) :=
  (∀ z ∈ Z, support z ⊆ A → support z ⊆ S) ∧
    (∀ z ∈ Z, support z ⊆ Aᶜ → support z ⊆ Sᶜ)

def Majority : Prop :=
  ∀ {M C : Type} (s : M → C) (Z : Space M), (∀ i, Shape Z (s ⁻¹' {i})) →
    ∀ A : Set M, ∃ B : Set C, Assigns Z A (s ⁻¹' B)

def ExpandCut : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ A B,
      Assigns (U.map f) A (s ⁻¹' B) → cutOrder U (t ⁻¹' B) ≤ cutOrder (U.map f) A

end GroupOptimization.GeneralDeltaIP.Device

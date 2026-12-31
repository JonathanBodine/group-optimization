import GeneralDeltaChallenges.CliquePlane

/-! # Simulating a scalar choice by three private sections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C R : Type} {A X U W : Space E} {S D P : Set E} {k n l : ℕ}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {tag : E → C}

abbrev Reading (M : Type) (k : ℕ) := Bits M →ₗ[ZMod 2] Bits (Fin k)

structure SectionGain (X : Space E) (S D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (h : Reading M k) : Prop where
  sub : D ⊆ S
  equal : (center X Dᶜ).map f = X.map f
  faithful : ∀ x ∈ center X Dᶜ, f x = 0 → x = 0
  slot : ∀ i ∈ contacts X f, ∃ e ∈ D, ∀ x ∈ center X Dᶜ, x e = f x i
  value : ∀ x ∈ center X Dᶜ, g x = h (f x)

def LiftsBit (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2) :=
  ∀ y ∈ X.map f, y ≠ 0 → ∃ x, Pair.Elementary X x ∧ f x = y ∧ g x β = a y

/-- Agreement at every individual nonzero vector of a binary plane
implies global agreement with the sum of three allowed functionals. -/
def ThreeTests : Prop :=
  ∀ {M : Type} [Fintype M] (Y : Space M) (A : Set (Bits M →ₗ[ZMod 2] ZMod 2))
    (b : Bits M →ₗ[ZMod 2] ZMod 2), finrank (ZMod 2) Y ≤ 2 → A.Nonempty →
    (∀ y ∈ Y, y ≠ 0 → ∃ a ∈ A, a y = b y) →
    ∃ q : Fin 3 → Bits M →ₗ[ZMod 2] ZMod 2, (∀ i, q i ∈ A) ∧
      ∀ y ∈ Y, ∑ i, q i y = b y

def ThreeSections : Prop :=
  ∀ {E M : Type} {k : ℕ} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    let X := center A Sᶜ
    ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2),
    finrank (ZMod 2) (X.map f) ≤ 2 → LiftsBit X f g β a →
    ∃ (D : Fin 3 → Set E) (h : Fin 3 → Reading M k),
      (∀ i, SectionGain X S (D i) f g (h i)) ∧ ∀ y ∈ X.map f, ∑ i, h i y β = a y

end GroupOptimization.GeneralDeltaIP.Clique

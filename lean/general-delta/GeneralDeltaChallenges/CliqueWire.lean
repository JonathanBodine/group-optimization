import GeneralDeltaChallenges.CliqueRelease

/-! # Graphs with vector gains as exact column lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C R : Type} {A X U W : Space E} {S D P : Set E} {k n l : ℕ}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {tag : E → C}

def GraphList {I : Type} (U : Space E) (a b : I → M) (h : I → Bits (Fin k)) :=
  ∃ q : I → E, (∀ x ∈ U, ∃ (p : Bits M) (u : Bits (Fin k)),
    ∀ i, x (q i) = p (a i) + p (b i) + h i ⬝ᵥ u) ∧
    ∀ (p : Bits M) (u : Bits (Fin k)), ∃ x ∈ U, ∀ i, x (q i) = p (a i) + p (b i) + h i ⬝ᵥ u

def privateSpace (A : Space E) (tag : E → C) (i : C) := center A (tag ⁻¹' {i})ᶜ

def boundary (A : Space E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (i : C) :=
  contacts (privateSpace A tag i) f

abbrev Wire (T : C → Set M) (r : C → M) :=
  {z : C × M // z.2 ∈ T z.1 ∧ z.2 ≠ r z.1}

variable {T : C → Set M} {r : C → M}

def Wire.source (z : Wire T r) := r z.val.1
def Wire.target (z : Wire T r) := z.val.2

def Wire.gain (h : C → Reading M k) (z : Wire T r) :=
  h z.val.1 (pair z.source z.target)

def WireMinor : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] {k : ℕ}
    (A U : Space E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r : C → M) (h : C → Reading M k),
    dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g → Independent A tag →
    (∀ i, ∃ J slot, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) J slot) →
    ∃ J, GraphList (center U J) (Wire.source (T := boundary A tag f) (r := r))
      Wire.target (Wire.gain h)

def WireTriple : Prop :=
  ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ} (U A W : Space E)
    (Q : Set E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (β : Fin k)
    (a : E → Bits M →ₗ[ZMod 2] ZMod 2) (r : E → M),
    SplitDisplay U Q l tag A W f g →
    (∀ i, (boundary A tag f i).Nonempty → r i ∈ boundary A tag f i) →
    (∀ i, LiftsBit (privateSpace A tag i) f g β (a i)) →
    ∃ (J : Fin 3 → Set E) (h : Fin 3 → E → Reading M k),
      (∀ t, GraphList (center U (J t)) (Wire.source (T := boundary A tag f) (r := r))
        Wire.target (Wire.gain (h t))) ∧
      ∀ i, ∀ y ∈ (privateSpace A tag i).map f, ∑ t, h t i y β = a i y

end GroupOptimization.GeneralDeltaIP.Clique

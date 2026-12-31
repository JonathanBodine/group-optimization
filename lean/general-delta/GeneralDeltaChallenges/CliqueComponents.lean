import GeneralDeltaChallenges.CliqueParents

/-! # Simultaneous nonzero readings on a coordinate component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E : Type}

def ClosedOn (A : Space E) (S : Set E) := ∀ x ∈ A, S.indicator x ∈ A

def Component (A : Space E) (S : Set E) :=
  S.Nonempty ∧ ClosedOn A S ∧ ∀ R ⊆ S, R.Nonempty → ClosedOn A R → R = S

def SplitComponents : Prop :=
  ∀ {E : Type} [Fintype E] (A : Space E),
    ∃ tag : E → E, Independent A tag ∧ ∀ e, Component A (tag ⁻¹' {tag e})

def Together : Prop :=
  ∀ {E : Type} [Fintype E] (A : Space E) (S : Set E), Component A S →
    ∀ f g : Bits E →ₗ[ZMod 2] ZMod 2,
      (∃ x ∈ center A Sᶜ, f x ≠ 0) → (∃ y ∈ center A Sᶜ, g y ≠ 0) →
      ∃ z, Pair.Elementary (center A Sᶜ) z ∧ f z ≠ 0 ∧ g z ≠ 0

def ExactTrace : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) ((center A Sᶜ).map f) ≤ 2 →
    ∀ z ∈ (center A Sᶜ).map f, z ≠ 0 →
      ∃ x, Pair.Elementary (center A Sᶜ) x ∧ f x = z

end GroupOptimization.GeneralDeltaIP.Clique

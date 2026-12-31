import GeneralDeltaChallenges.CliqueComponents

/-! # Private words and the extra bits in a clique display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

/-- On rank at most three, at most one nonzero trace lacks an elementary witness. -/
def SixImages : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) ((center A Sᶜ).map f) ≤ 3 →
    ∀ y ∈ (center A Sᶜ).map f, y ≠ 0 →
    ∀ z ∈ (center A Sᶜ).map f, z ≠ 0 → y ≠ z →
      ∃ x, Pair.Elementary (center A Sᶜ) x ∧ (f x = y ∨ f x = z)

def GainSplit : Prop :=
  ∀ {E : Type} [Fintype E] (U W : Space E) (k : ℕ), W ≤ U → distance U W ≤ k →
    ∃ g : Bits E →ₗ[ZMod 2] Bits (Fin k), dual U = dual W ⊓ LinearMap.ker g

def RefineComponents : Prop :=
  ∀ {E C M : Type} [Fintype E] [Fintype M] (A : Space E)
    (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M), Pair.Cells A tag f →
    ∃ t : E → E, Refines t tag ∧ Pair.Cells A t f ∧ ∀ i, Component A (t ⁻¹' {t i})

/-- The coordinate components are the cells. The private equations are
recorded by their kernel A, before the public readings f and gain bits g. -/
structure SplitDisplay [Fintype E] [Fintype M] (U : Space E) (Q : Set E) (l : ℕ)
    (t : E → E) (A W : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) : Prop where
  le : W ≤ U
  dist : distance U W ≤ k
  visible : dual W = A ⊓ LinearMap.ker f
  extra : dual U = dual W ⊓ LinearMap.ker g
  cells : Pair.Cells A t f
  indecomposable : ∀ i, Component A (t ⁻¹' {t i})
  marked : Pair.Marked t Q l

def SplitCost : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (Q : Set E) (k l : ℕ), Display U Q k l →
    ∃ (M : Type) (_ : Fintype M) (t : E → E) (A W : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      SplitDisplay U Q l t A W f g

end GroupOptimization.GeneralDeltaIP.Clique

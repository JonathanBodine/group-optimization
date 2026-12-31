import GeneralDeltaChallenges.SafeThresholds

/-!
# Separating the vertices which can change effectiveness

In a cover of the lattice, all vertices being switched are equivalent
under implication. Such a switch is critical if exactly one of the two
states has a nonzero attainable total value.

The parameter R in the second statement serves both as a covering
radius and as an additive distance error.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

def CriticalSpacing : Prop :=
  ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q L : ℕ}, Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ h : V → ℝ, D.Height h L → ∀ A : Finset V, (∀ x ∈ A, D.Critical x) →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 4*((L : ℝ)+1) < |h x - h y|) → A.card ≤ 2*q

def CriticalCover : Prop :=
  ∀ q L : ℕ, ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I],
      Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ),
        (∀ i, S i ∈ D.L) → (∀ i, 0 ≤ w i) → D.Local S w L →
        ∃ (h : V → ℝ) (A : Finset V), D.Height h L ∧ A.card ≤ 2*q ∧
          (∀ x, D.Critical x → ∃ y ∈ A, |h x - h y| ≤ R) ∧
          (∀ x y, D.Implies x y → cutDistance S w x y ≤ 2*|h x - h y|) ∧
          (∀ x y, D.Critical x → D.Critical y →
            cutDistance S w x y ≤ R + C*|h x - h y|)

def CoverReduction : Prop := CriticalSpacing → CriticalCover

end GroupOptimization.GeneralDeltaIP.Packing

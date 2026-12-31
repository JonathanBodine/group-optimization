import GeneralDeltaChallenges.IntervalPins

/-!
# Sparsity and safe height thresholds

Thresholds are safe if all comparable cuts with the selected label
have value zero. This form works from either end of a lattice interval,
independently of how the other endpoint is chosen.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

namespace CutSystem

variable {I V G : Type} [DecidableEq V] [Fintype V] [Fintype I] [AddCommGroup G]
  (D : CutSystem I V G)

def above (h : V → ℝ) (r : ℝ) : Finset V := univ.filter fun x ↦ r ≤ h x

def Height (h : V → ℝ) (L : ℕ) : Prop :=
  (∀ t : ℝ, above h t ∈ D.L) ∧
  (∀ i, ∀ x ∈ D.scope i, ∀ y ∈ D.scope i, |h x - h y| ≤ (L : ℝ))

def Anchor (E : Finset V) : Prop :=
  E ∈ D.L ∧ ¬ D.Effective E ∧ ∃ a, D.Admits E a ∧
    ∀ Z ∈ D.L, (E ⊆ Z ∨ Z ⊆ E) → ∀ b, D.Admits Z b →
      (∑ i, (b i).1) = ∑ i, (a i).1 → (∑ i, (b i).2) = 0

end CutSystem

def SparseCuts : Prop :=
  ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ}, Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
    ∀ {R : Type} [Fintype R] (X : R → Finset V), (∀ r, X r ∈ D.L) →
      (∀ r, D.Effective (X r)) → Pairwise (fun r s ↦ D.Apart (X r) (X s)) →
      Fintype.card R ≤ 2*q

def SafeThresholds : Prop :=
  ∀ q L : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I],
      Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ h : V → ℝ, D.Height h L → ∀ t : ℝ,
        ∃ s : ℝ, t ≤ s ∧ s ≤ t+B ∧ D.Anchor (CutSystem.above h s)

end GroupOptimization.GeneralDeltaIP.Packing

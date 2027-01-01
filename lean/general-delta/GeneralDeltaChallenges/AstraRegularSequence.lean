import GeneralDeltaChallenges.AstraRegularWall
import GeneralDeltaChallenges.Paper3Uniform
import GeneralDeltaChallenges.Paper3Valuation
import GeneralDeltaChallenges.RationalWallLabelled

/-! # Minimal counterexamples and their walls, §7

The sequence starts at index zero, corresponding to threshold one.
The hypotheses only involve the displayed family and the smaller caps.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Saturation Cap Minimum GroupOptimization.GeneralDeltaIP.Flag

variable {E : ℕ → Type} [∀ n, Fintype (E n)]

def Grows (u : ℕ → ℕ) := ∀ a, ∃ N, ∀ n ≥ N, a ≤ u n

def Family (D k : ℕ) (s : ℕ → ℕ) (L : ∀ n, Submodule ℚ (E n → ℚ)) : Prop :=
  Grows (fun n ↦ Nat.card (E n)) ∧ Grows (fun n ↦ regularDistance (modTwo (L n))) ∧
  ∀ n, rho (L n) ≤ D ∧ nonregularity (modTwo (L n)) ≤ k ∧
    nonregularity (dual (modTwo (L n))) ≤ k ∧ Controlled (modTwo (L n)) s

/-- 7.3. Uniform boundedness below D follows by taking the bound at D-1. -/
def MinimalSequence : Prop :=
  ∀ D : ℕ, (∃ a : ℕ, ∀ {I : Type} [Fintype I] (U : Submodule ℚ (I → ℚ)),
    rho U < D → regularCost (modTwo U) ≤ a) →
  ∀ {E : ℕ → Type} [∀ n, Fintype (E n)] (L : ∀ n, Submodule ℚ (E n → ℚ)),
    (∀ n, Minimal D (n+1) (L n)) →
    2 ≤ D ∧ (∀ n, modTwo (dual (L n)) = dual (modTwo (L n))) ∧
    ∃ s : ℕ → ℕ, Monotone s ∧ (∀ j, 0 < s j) ∧
      Family D (2 * Nat.log 2 D) s L ∧ Family D (2 * Nat.log 2 D) s (fun n ↦ dual (L n))

def Excludes (U : ∀ n, Space (E n)) (p : ℕ) : Prop :=
  ∀ n m, p ≤ m → ¬ HasMinor (U n) (Clique.gradient m) ∧ ¬ HasMinor (dual (U n)) (Clique.gradient m)

/-- 7.10. The specified labels remain marked in the approximation. -/
def LargeCliques : Prop := ∀ k, Paper.S3.FlagApprox k

/-- 7.11. Includes every term of the sequence. -/
def NoClique : Prop :=
  ∀ k : ℕ, ∀ s : ℕ → ℕ, Monotone s →
  ∀ {E : ℕ → Type} [∀ n, Fintype (E n)] (U : ∀ n, Space (E n)),
    (∀ n, nonregularity (U n) ≤ k) → (∀ n, Controlled (U n) s) →
    Grows (fun n ↦ regularDistance (U n)) → ∃ p ≥ 5, Excludes U p

def Retained (D k : ℕ) (s : ℕ → ℕ) (p : ℕ) (L : ∀ n, Submodule ℚ (E n → ℚ)) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧
    Family (E := fun n ↦ E (f n)) D k s (fun n ↦ L (f n)) ∧
    Excludes (E := fun n ↦ E (f n)) (fun n ↦ modTwo (L (f n))) p ∧
    ∀ n, ∃ t ≥ n+4, RationalWall.On (L (f n)) t

/-- 7.17. Applies to every family satisfying the conclusions of 7.3. -/
def WallSequence : Prop :=
  ∀ D k : ℕ, ∀ s : ℕ → ℕ, Monotone s →
  ∀ {E : ℕ → Type} [∀ n, Fintype (E n)] (L : ∀ n, Submodule ℚ (E n → ℚ)),
    Family D k s L → ∃ p ≥ 5, Excludes (fun n ↦ modTwo (L n)) p ∧
      (Retained D k s p L ∨ Retained D k s p (fun n ↦ dual (L n)))

end GroupOptimization.GeneralDeltaIP.Astra.Regular

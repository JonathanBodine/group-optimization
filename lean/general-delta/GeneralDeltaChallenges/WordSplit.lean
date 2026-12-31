import GeneralDeltaChallenges.Supplied

/-! # Splitting large multiples in a TU kernel

These interfaces isolate the binary word problem in 0fb6a692a7955117
from the signed integral decomposition in b2d788c4b9fb8b26.
The common-basis determinant condition is stated on the whole stack.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

structure BoundedStack (d : ℕ) : Prop where
  tu : T.IsTotallyUnimodular
  full : LinearIndependent ℚ (overQ T).row
  pivot : ∃ I, ((fromRows T W).submatrix id I).det ≠ 0
  bound : ∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d

/-- A single proper cut of an integral word of large content. -/
def ProperCuts (B : ℕ) : Prop :=
  ∀ (u : Fin N → ℤ) (p q : Fin r → ℤ) (n : ℕ),
    T *ᵥ u = 0 → q ⬝ᵥ p = 1 → W *ᵥ u = (n : ℤ) • p → B < n →
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i)

def WordCuts (B : ℕ) : Prop :=
  ∀ (u : Fin N → ℤ) (p q : Fin r → ℤ) (n : ℕ),
    (∀ i, u i = 0 ∨ u i = 1) → T *ᵥ u = 0 → q ⬝ᵥ p = 1 →
    W *ᵥ u = (n : ℤ) • p → B < n →
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, 0 ≤ v i ∧ v i ≤ u i

def BinarySplitting (a d B : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → BoundedStack T W d → WordCuts T W B

def SignedCopies : Prop :=
  ∀ {a d B : ℕ}, BinarySplitting a d B →
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → BoundedStack T W d → ProperCuts T W B

def CutEquivalence : Prop :=
  ∀ {N h r B : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    0 < B → (ProperCuts T W B ↔ Splits T W B)

def WordReduction : Prop :=
  ∀ a d, TUSplitting a d ↔ ∃ B, 0 < B ∧ BinarySplitting a d B

/-- A uniform small-lift statement, specialized to TU equations with
no prescribed deletions and to supports of binary kernel words. -/
def WordRounding (a d : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d →
      ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), (∀ i, 0 ≤ x i ∧ x i ≤ ε * (z i : ℝ)) →
      (T.map (Int.castRingHom ℝ)) *ᵥ x = 0 →
      (W.map (Int.castRingHom ℝ)) *ᵥ x = (L : ℝ) • (fun j ↦ (p j : ℝ)) →
      ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧ W *ᵥ v = (L : ℤ) • p ∧ ∀ i, 0 ≤ v i ∧ v i ≤ z i

def RoundingReduction : Prop :=
  ∀ a d, WordRounding a d → TUSplitting a d

end GroupOptimization.GeneralDeltaIP.Gain

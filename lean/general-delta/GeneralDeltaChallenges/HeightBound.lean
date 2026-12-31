import GeneralDeltaChallenges.HeightTests

/-! # Rounding heights against integral test intervals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

def Achieves (z : Fin n → ℤ) (l u : Fin n → ℝ) (a : ℝ) :=
  ∃ x, Inside l u x ∧ realGain z ⬝ᵥ x = a

def Interpolate : Prop :=
  ∀ {n : ℕ} (z : Fin n → ℤ) (l u : Fin n → ℝ) (a b c : ℝ),
    Achieves z l u a → Achieves z l u b → a ≤ c → c ≤ b → Achieves z l u c

def Preserves (a b : ℝ) :=
  (∀ k : ℤ, a ≤ k → b ≤ k) ∧ (∀ k : ℤ, k ≤ a → k ≤ b)

def Move : Prop :=
  ∀ {n : ℕ} (z l u : Fin n → ℤ) (a b : ℝ),
    Achieves z (realGain l) (realGain u) a → Preserves a b →
      Achieves z (realGain l) (realGain u) b

def truncate (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

def Truncate : Prop :=
  ∀ {n : ℕ} (D : Atlas n), D.Valid → ∀ (x : Fin n → ℝ) p, Inside 0 1 x →
    D.Realizes x p → ∃ y : Fin n → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧
      D.Realizes (realGain y) (fun v ↦ (truncate (p v) : ℝ))

def Layers : Prop :=
  ∀ {n : ℕ} (D : Atlas n), D.Valid → ∀ (x : Fin n → ℤ) p,
    (∀ i, x i = 0 ∨ x i = 1) → D.Realizes (realGain x) p → D.Integral p →
    ∀ (v : D.V) (m : ℕ), (m : ℝ) ≤ |p v| →
      ∃ f : Fin m → Fin n → ℤ, (∀ j, (∀ i, f j i = 0 ∨ f j i = 1) ∧ f j ≠ 0 ∧
        ∃ q, D.Realizes (realGain (f j)) q) ∧ ∀ i, ∑ j, f j i ≤ x i

def HeightBound : Prop :=
  ∀ {n k c : ℕ} (U : Matrix (Fin k) (Fin n) ℤ) (D : Atlas n),
    D.Valid → D.Presents U univ → U *ᵥ (1 : Fin n → ℤ) = 0 → PackLimit U univ c →
      D.Bounded univ (3*c+3)

end GroupOptimization.GeneralDeltaIP.Terrain

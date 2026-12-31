import GeneralDeltaChallenges.BasePricing

/-! # Transferring an encoded pricing algorithm to all nearby equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- Columns forming an identity up to an overall scale. -/
def Scaled {q N : ℕ} (K : Matrix (Fin q) (Fin N) ℤ) (a : ℕ) : Prop :=
  ∃ I : Fin q → Fin N, K.submatrix id I = (a : ℤ) • 1

def ScaledStack : Prop :=
  ∀ {N h q r C a D : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ),
    MaxMinors T D → rowSpace T ≤ rowSpace K → 0 < a → Scaled K a →
    rho (rowSpace K) ≤ C → Additional T K W →
      MaxMinors (fromRows T W) (C * (D * a^r))

/-- The uniform bound is independent of both dimensions. No size bound
on the entries of the input presentation T occurs in this step. -/
def ScaledEffects : Prop :=
  ∀ (F : Family) (D C a k d : ℕ), 0 < a → D ≤ d → C * (D * a^k) ≤ d →
    ClassSplitting F k d → ∃ B : ℕ, 0 < B ∧
    ∀ {N h q r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ),
      LinearIndependent ℚ (overQ T).row → rho (rowSpace T) ≤ D → Fits F T →
      rowSpace T ≤ rowSpace K → Scaled K a → rho (rowSpace K) ≤ C →
      r ≤ k → Additional T K W → Splits T W B ∧ FullGains T W d

namespace Comparison

variable (F : Comparison)

def encoded (z : Value) (I : Box F.n) (c : Fin F.n → ℤ) : Value :=
  .pair (F.input I c) z

structure Close (E : Encoding) (D g k : ℕ) (z : Value) : Prop where
  full : LinearIndependent ℚ (overQ F.H).row
  cap : rho (rowSpace F.H) ≤ D
  order : F.L.m ≤ g
  basis : LinearIndependent ℚ (overQ F.T).row
  small : rho (rowSpace F.T) ≤ D
  near : Binary.distance (rowSpace F.H) (rowSpace F.T) ≤ k
  display : E F.n (rowSpace F.T) z

end Comparison

def DisplayPricingAt (E : Encoding) (D g k : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (F : Comparison) (z : Value), F.Close E D g k z →
    ∀ (I : Box F.n) (c : Fin F.n → ℤ),
    let x := F.encoded z I c
    Runs q d e (cost x) x (F.optimal I c)

def DisplayTransfer : Prop :=
  ∀ (E : Encoding) (F : Family) (D : ℕ), 0 < D → Represents E F →
    (∀ k d, 0 < d → ClassSplitting F k d) → BasePricing E D →
      ∀ g k, DisplayPricingAt E D g k

end GroupOptimization.GeneralDeltaIP.Gain

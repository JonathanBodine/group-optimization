import GeneralDeltaChallenges.Nested
import GeneralDeltaChallenges.OddProgram

/-! # Short flag bases and surjective equations, Lemma 2.5 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

open GroupSFM GroupSFM.Machine

def small (U : Matrix (Fin r) (Fin n) ℤ) (M : ℕ) : Prop :=
  ∀ i j, (U i j).natAbs ≤ M

/-- The added rows work with every prescribed basis of the first lattice. -/
def Extends (X Y : Submodule ℚ (Fin n → ℚ)) (U : Matrix (Fin r) (Fin n) ℤ) : Prop :=
  small U (rho X - 1 + r * rho Y) ∧ (X = ⊥ → small U (rho Y)) ∧
  ∀ {h : ℕ} (b : Basis (Fin h) ℤ (integralPoints X)),
    ∃ B : Basis (Fin h ⊕ Fin r) ℤ (integralPoints Y),
      (∀ i, (B (.inl i)).val = (b i).val) ∧ (∀ j, (B (.inr j)).val = U j)

def Equations (X Y : Submodule ℚ (Fin n → ℚ)) (W : Matrix (Fin r) (Fin n) ℤ) : Prop :=
  small W (rho Y - 1 + r * rho X) ∧
  (∀ y ∈ Y, y ∈ X ↔ overQ W *ᵥ y = 0) ∧
  (∀ v : Fin r → ℤ, ∃ y ∈ integralPoints Y, W *ᵥ y = v) ∧
  ∀ (x a : Fin n → ℚ) (S : ℕ), x - a ∈ Y → 1 ≤ S →
    ((∃ z ∈ X, ∃ u : Fin n → ℤ, x - a = z + (S : ℚ) • intVec ℚ u) ↔
      ∃ v : Fin r → ℤ, overQ W *ᵥ (x - a) = (S : ℚ) • intVec ℚ v)

def Extension : Prop :=
  ∀ {n : ℕ} (X Y : Submodule ℚ (Fin n → ℚ)), X ≤ Y →
    ∃ U : Matrix (Fin (finrank ℚ Y - finrank ℚ X)) (Fin n) ℤ, Extends X Y U

def Surjection : Prop :=
  ∀ {n : ℕ} (Z Y : Submodule ℚ (Fin n → ℚ)), Z ≤ Y →
    ∃ W : Matrix (Fin (finrank ℚ Y - finrank ℚ Z)) (Fin n) ℤ, Equations Z Y W

def input (H : Matrix (Fin h) (Fin n) ℤ) (K : Matrix (Fin k) (Fin n) ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.integerMatrix H) (.integerMatrix K)))

/-- The initial basis can be omitted on input. If one is supplied, keep it and append U. -/
def correct (H : Matrix (Fin h) (Fin n) ℤ) (K : Matrix (Fin k) (Fin n) ℤ) (out : Value) : Prop :=
  let X := Cap.rowSpace H
  let Y := Cap.rowSpace K
  ∃ (T : Matrix (Fin h) (Fin n) ℤ) (U W : Matrix (Fin (k-h)) (Fin n) ℤ),
    out = .pair (.integerMatrix T) (.pair (.integerMatrix U) (.integerMatrix W)) ∧
    small T (rho X) ∧ (∃ b : Basis (Fin h) ℤ (integralPoints X), ∀ i, (b i).val = T i) ∧
    Extends X Y U ∧ Equations X Y W

def Program : Prop :=
  ∀ D : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {h k n : ℕ} (H : Matrix (Fin h) (Fin n) ℤ) (K : Matrix (Fin k) (Fin n) ℤ),
      LinearIndependent ℚ (overQ H).row → LinearIndependent ℚ (overQ K).row →
      Cap.rowSpace H ≤ Cap.rowSpace K →
      rho (Cap.rowSpace H) ≤ D → rho (Cap.rowSpace K) ≤ D →
      Runs q d e (h+k+n) (input H K) (correct H K)

def ShortFlagBases : Prop := Extension ∧ Surjection ∧ Program

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

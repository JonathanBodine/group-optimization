import GeneralDeltaChallenges.IntegralKernel
import GeneralDeltaChallenges.Parallel

/-! # Making a kernel regular on the support of a small lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

/-- The local coordinates of any ambient kernel vector belong to the
factor. They can also be replaced by any vector of the factor. -/
structure Component (T : Matrix (Fin h) (Fin N) ℤ) (U : Matrix (Fin k) (Fin n) ℤ)
    (e : Fin n → Fin N) : Prop where
  inj : Injective e
  project : ∀ x, realMatrix T *ᵥ x = 0 → realMatrix U *ᵥ (x ∘ e) = 0
  replace : ∀ x y, realMatrix T *ᵥ x = 0 → realMatrix U *ᵥ (y ∘ e) = 0 →
    (∀ j, j ∉ Set.range e → y j = x j) → realMatrix T *ᵥ y = 0

def Within (x y : Fin n → ℝ) : Prop := ∀ i, y i = 0 → x i = 0

def Roundable (U : Matrix (Fin k) (Fin n) ℤ) (y : Fin n → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ), Within x y → realMatrix U *ᵥ x = 0 →
    ∃ z : Fin n → ℤ, U *ᵥ z = 0 ∧ ∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉

def Load (x : Fin N → ℝ) (δ : ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ δ

def Leveled (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (p : Fin r → ℤ) (δ : ℝ) (x : Fin N → ℝ) :=
  Load x δ ∧ realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain p

/-- The gain rows can couple different factors. We preserve their
total value and shrink the support, with a uniform change of scale. -/
def Flexible (P : Gain.Family) (a d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {N n h k r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (U : Matrix (Fin k) (Fin n) ℤ) (e : Fin n → Fin N),
      r ≤ a → Gain.Frame T W d → Component T U e → Fits P U →
      ∀ (p : Fin r → ℤ) (x : Fin N → ℝ), Leveled T W p δ x →
        ∃ y, Leveled T W p ε y ∧ Within y x ∧ Roundable U (y ∘ e)

def RegularPart : Prop := ∀ a d, Flexible TUFamily a d

def Combine : Prop := ∀ (P Q : Gain.Family) a d,
  Flexible P a d → Flexible Q a d → Flexible (Flow.Parallel P Q) a d

def FlexLift : Prop := ∀ P a d, 0 < d → Flexible P a d → ClassLift P a d

end GroupOptimization.GeneralDeltaIP.Terrain

import GeneralDeltaChallenges.Halving
import TrimodularChallenges.Toolkit

/-! # The scalar case of conformal splitting

When the comparison equations are TU and the gain has one row, a
positive conformal circuit suffices at each step. This special case
of b2d788c4b9fb8b26 avoids any rounding theorem for several gains.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Circuits

variable {N h : ℕ}

/-- A positive scalar gain admits a small positive increment inside the
signed coordinate box. The sign of the input may be reversed. -/
def SmallStep (T : Matrix (Fin h) (Fin N) ℤ) (w : Fin N → ℤ) (d : ℕ) : Prop :=
  ∀ u : Fin N → ℤ, T *ᵥ u = 0 → 0 < w ⬝ᵥ u →
    ∃ v, T *ᵥ v = 0 ∧ 0 < w ⬝ᵥ v ∧ w ⬝ᵥ v ≤ (d : ℤ) ∧
      ∀ j, min 0 (u j) ≤ v j ∧ v j ≤ max 0 (u j)

def CircuitStep : Prop :=
  ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (w : Fin N → ℤ),
    T.IsTotallyUnimodular →
    (∀ q, Circuit (null T) q → |w ⬝ᵥ q| ≤ (d : ℤ)) → SmallStep T w d

/-- Bounding circuit evaluations needs no total unimodularity. -/
def CircuitGainBound : Prop :=
  ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ),
    LinearIndependent ℚ (overQ T).row →
    (∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ d) →
    ∀ q, Circuit (null T) q → |W 0 ⬝ᵥ q| ≤ (d : ℤ)

def ScalarSplitting : Prop :=
  ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ),
    SmallStep T (W 0) d → Splits T W d

def SingleGain : Prop :=
  ∀ {N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ),
    T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    (∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ d) → Splits T W d

end GroupOptimization.GeneralDeltaIP.Gain

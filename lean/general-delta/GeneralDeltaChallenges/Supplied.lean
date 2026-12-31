import GeneralDeltaChallenges.Complement
import GeneralDeltaChallenges.Binary

/-! # Pricing given a totally unimodular comparison

This interface asks only for the equations of the comparison space.
Both sets of complementary rows and all the branch data are internal.
The two numbers k and a distinguish distance from the number of gains.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Module

/-- The TU special case of conformal splitting. Its constant must be
uniform in both dimensions of the equation matrix. -/
def TUSplitting (a d : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a → T.IsTotallyUnimodular →
    LinearIndependent ℚ (overQ T).row →
    (∃ I, ((fromRows T W).submatrix id I).det ≠ 0) →
    (∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d) → Splits T W B

def SingleSplitting : Prop := ∀ d : ℕ, 0 < d → TUSplitting 1 d

structure Comparison where
  n : ℕ
  p : ℕ
  h : ℕ
  L : Labelling.{0} n
  H : Matrix (Fin p) (Fin n) ℤ
  b : Fin p → ℤ
  T : Matrix (Fin h) (Fin n) ℤ

namespace Comparison

variable (F : Comparison)

def input (I : Box F.n) (c : Fin F.n → ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.integerMatrix F.H) (.integerVector F.b))
      (.pair (.integerMatrix F.T) (.pair F.L.input (.pair I.input (.integerVector c)))))

def joint := Cap.rowSpace F.H ⊔ Cap.rowSpace F.T

structure Promised (D g k a : ℕ) : Prop where
  full : LinearIndependent ℚ (overQ F.H).row
  cap : Cap.rho (Cap.rowSpace F.H) ≤ D
  order : F.L.m ≤ g
  basis : LinearIndependent ℚ (overQ F.T).row
  tu : F.T.IsTotallyUnimodular
  near : Binary.distance (Cap.rowSpace F.H) (Cap.rowSpace F.T) ≤ k
  excess : finrank ℚ F.joint ≤ F.h + a

def feasible (I : Box F.n) (x : Fin F.n → ℤ) : Prop :=
  I.Contains x ∧ F.H *ᵥ x = F.b ∧ label F.L.γ x = F.L.r

def optimal (I : Box F.n) (c : Fin F.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, F.feasible I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ F.feasible I x ∧
    ∀ y, F.feasible I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Comparison

def SuppliedAt (D g k a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ F : Comparison, F.Promised D g k a →
    ∀ (I : Box F.n) (c : Fin F.n → ℤ),
    let x := F.input I c
    Runs q d e (cost x) x (F.optimal I c)

def jointBound (D k : ℕ) := (2 * k).choose k * D

def gainBound (D k a : ℕ) := jointBound D k * (jointBound D k).factorial ^ a

def SuppliedReduction : Prop :=
  ∀ D g k a : ℕ, 0 < D → TUSplitting a (gainBound D k a) → SuppliedAt D g k a

def SuppliedOne : Prop :=
  ∀ D g k : ℕ, 0 < D → SuppliedAt D g k 1

end GroupOptimization.GeneralDeltaIP.Gain

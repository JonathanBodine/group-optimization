import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaChallenges.OddChart
import GeneralDeltaChallenges.Normal
import Mathlib.Data.Nat.Factorization.Basic

/-! # Bounded descent to a chart with odd denominators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def chart (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  ((overQ H).submatrix id I)⁻¹ * overQ H

def valid (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  ((overQ H).submatrix id I).det ≠ 0

def cost (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  (normalized H I).factorization 2

def bad (q : ℚ) := 2 ∣ q.den

def ready (A : Matrix (Fin r) (Fin n) ℚ) := ∀ i j, ¬ bad (A i j)

def bit (q : ℚ) := q.num % 2

def reduce (A : Matrix (Fin r) (Fin n) ℚ) := A.map bit

def Ratio : Prop :=
  ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
    normalized H I ≠ 0 ∧ ∀ (i : Fin r) (j : Fin n),
      let q := chart H I i j
      normalized H I * q.num.natAbs = normalized H (update I i j) * q.den

def Decrease : Prop :=
  ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
    ∀ i j, bad (chart H I i j) → valid H (update I i j) ∧ cost H (update I i j) < cost H I

def Reduce : Prop :=
  ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n),
    valid H I → ready (chart H I) →
    (chart H I).submatrix id I = 1 ∧
    (reduce (chart H I)).submatrix id I = 1 ∧
    Binary.rowSpace (reduce (chart H I)) = modTwo (Cap.rowSpace H) ∧
    LinearIndependent (ZMod 2) ((reduce (chart H I)).map (Int.castRingHom (ZMod 2))).row ∧
    ¬ 2 ∣ normalized H I

end GroupOptimization.GeneralDeltaIP.OddPivot

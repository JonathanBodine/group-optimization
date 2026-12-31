import GeneralDeltaChallenges.DisplayIP
import GeneralDeltaChallenges.ColumnLoss
import GeneralDeltaChallenges.ExtendRows
import GeneralDeltaChallenges.SignedFactor
import GeneralDeltaChallenges.GroundTest

/-! # Finding a grounded comparison after discarding exceptional rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading.Core

variable {m n p : ℕ}

def exceptions (A : Matrix (Fin m) (Fin n) ℤ) := univ.filter fun e ↦ ¬ Simple (A e)

def clean (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun e j ↦ if Simple (A e) then A e j else 0

def orient (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun e j ↦ if A e j = 0 then 0 else
    if ∀ i, A e i ≠ 0 → j ≤ i then 1 else -1

def Oriented : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ e, Simple (A e)) →
    (orient A)ᵀ.IsTotallyUnimodular ∧
      (orient A).map (Int.castRingHom (ZMod 2)) = A.map (Int.castRingHom (ZMod 2))

structure Chosen (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin p → Fin n) : Prop where
  inj : Function.Injective s
  full : LinearIndependent ℚ (overQ ((orient A)ᵀ.submatrix s id)).row
  span : rowSpace ((orient A)ᵀ.submatrix s id) = rowSpace (orient A)ᵀ

def Selected : Prop :=
  ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ e, Simple (A e)) →
    ∀ s : Fin p → Fin n, Chosen A s →
      grounded (A.submatrix id s) ∧ p = (A.map (Int.castRingHom (ZMod 2))).rank

def Inherited : Prop :=
  ∀ {D p : ℕ} (I : Instance), I.Promised D →
    ∀ (f : Fin p → Fin I.m) (s : Fin p → Fin I.n),
      ((clean I.A).submatrix f s).det.natAbs ≤ D

def Near : Prop :=
  ∀ {D p : ℕ} (I : Instance), I.Promised D →
    ∀ s : Fin p → Fin I.n, Chosen (clean I.A) s →
      nearMatrix D (Nat.log 2 D + 2 * (exceptions I.A).card) I.m I.kernel
        (raw ((clean I.A).submatrix id s))

def Find : Prop :=
  ∀ D k, 0 < D → ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised D →
    (exceptions I.A).card ≤ k →
      Runs q d e (I.m + I.n) I.input (nearMatrix D (Nat.log 2 D + 2 * k) I.m I.kernel)

def Solve : Prop :=
  ∀ D k, 0 < D → SolvesOn fun I ↦ I.Promised D ∧ (exceptions I.A).card ≤ k

end Reading.Core

end GroupOptimization.GeneralDeltaIP.Gain

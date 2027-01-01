import GeneralDeltaChallenges.PortConnected
import GeneralDeltaChallenges.PortFundamental
import GeneralDeltaChallenges.AstraSystems

/-! # Lemma 11.1. All differences inside a connected TU block. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Endpoints

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Circuits PortSign PortMinor

variable {p n m r k : ℕ} {T : Matrix (Fin p) (Fin n) ℤ} {I : Fin p → Fin n}
  {P : Matrix (Fin m) (Fin n) ℚ} {a : Fin k → Fin m → ℚ}

/-- A directed difference is realized by an integral primitive circuit. -/
def Reads (T : Matrix (Fin p) (Fin n) ℤ) (P : Matrix (Fin m) (Fin n) ℚ)
    (y : Fin m → ℚ) :=
  ∃ z, Circuit (null T) z ∧ P *ᵥ intVec ℚ z = y

def used (T : Matrix (Fin p) (Fin n) ℤ) (P : Matrix (Fin m) (Fin n) ℚ)
    (a : Fin k → Fin m → ℚ) :=
  {i | ∃ j, i ≠ j ∧ Reads T P (a i - a j)}

def chain (v : Fin (r+1) → Fin m → ℚ) :=
  Matrix.of fun i (j : Fin r) ↦ (v j.castSucc - v j.succ) i

def Permitted (T : Matrix (Fin p) (Fin n) ℤ) (P : Matrix (Fin m) (Fin n) ℚ)
    (a : Fin k → Fin m → ℚ) :=
  ∀ y, Reads T P y → y = 0 ∨ ∃ i j, y = a i - a j

/-- The factorization is unique for each ordering of the used list.
Uniqueness even holds among matrices without a rank or pivot condition. -/
def TerminalDifferences : Prop :=
  ∀ {p n m k r : ℕ} (T : Matrix (Fin p) (Fin n) ℤ) (I : Fin p → Fin n)
    (P : Matrix (Fin m) (Fin n) ℚ) (a : Fin k → Fin m → ℚ),
    T.IsTotallyUnimodular → T.submatrix id I = 1 → (∀ i, P.col (I i) = 0) →
    AffineIndependent ℚ a → Permitted T P a → spans T I → P.rank = r → 0 < r →
    (used T P a).ncard = r+1 ∧
    (∀ i ∈ used T P a, ∀ j ∈ used T P a, i ≠ j → Reads T P (a i - a j)) ∧
    ∀ u : Fin (r+1) → Fin k, Injective u → Set.range u = used T P a →
      ∃ A : Matrix (Fin r) (Fin n) ℤ,
        P = chain (a ∘ u) * overQ A ∧ LinearIndependent ℚ (overQ A).row ∧
        (∀ i, A.col (I i) = 0) ∧
        ∀ H : Matrix (Fin r) (Fin n) ℚ, P = chain (a ∘ u) * H → H = overQ A

end GroupOptimization.GeneralDeltaIP.Astra.Endpoints

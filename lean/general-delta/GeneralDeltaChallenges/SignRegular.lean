import GeneralDeltaChallenges.SignProgram

/-! # Recognizing a regular space from an arbitrary binary presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open BinaryCode

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}

def witness (A : Matrix (Fin r) (Fin n) (ZMod 2)) := signed (basis A)

def Realizes (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (M : Matrix (Fin r) (Fin n) ℤ) :=
  M.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ M).row ∧ Binary.rowSpace M = V

def AtBasis : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Binary.Regular (space A) ↔ Signable (basis A)

def Witness : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Binary.Regular (space A) ↔ Realizes (space A) (witness A)

def answer (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Value.pair (.bit (decide (Binary.Regular (space A)))) (.integerMatrix (witness A))

def Recognition : Prop :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (source A) (fun z ↦ z = answer A)

end GroupOptimization.GeneralDeltaIP.SignTable

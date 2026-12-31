import GeneralDeltaChallenges.SignRows

/-! # An explicit signing program with a correctness bit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def source (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (BinaryCode.matrix A))

def output (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Value.pair (.bit (decide (Signable A))) (.integerMatrix (signed A))

def Program : Prop :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (source A) (fun z ↦ z = output A)

end GroupOptimization.GeneralDeltaIP.SignTable

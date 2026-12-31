import GeneralDeltaChallenges.Envelope

/-! # Reducing approximate graph recovery to the case of a containing space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def accepted (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (k : ℕ) (y : Value) :=
  ∃ (p : ℕ) (a c : Fin n → Fin p), Binary.codimSum V (tension (ZMod 2) a c) ≤ k ∧
    y = graph a c

def reply (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (t k : ℕ) (y : Value) :=
  (¬ contains V t ∧ y = noResult) ∨ ∃ z, accepted V k z ∧ y = withResult z

def SolveAt (t k : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (reply (space A) t k)

def Reduction : Prop :=
  ∀ b t k, b + 12 * 2^b ≤ t → SolveAt t k → RecoverGraph.At b (b+k)

def AfterExtension : Prop :=
  (∀ b, SolveAt (RecoverGraph.z b) (RecoverGraph.z b + 2 * RecoverGraph.groups b)) →
    RecoverGraph.Recovery

end GroupOptimization.GeneralDeltaIP.Envelope

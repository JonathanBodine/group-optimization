import GeneralDeltaChallenges.PathGraphic
import GeneralDeltaChallenges.Cost

/-! # Recovering a nearby graph from a binary matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V : Submodule (ZMod 2) (Fin n → ZMod 2)}

def z (b : ℕ) := b + 12 * 2^b + 2

def groups (b : ℕ) := 2^(z b) * (1 + (4 * 2^(z b) + 1)^2)

def limit (b : ℕ) := 2*b + z b + 2 * groups b

def near (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (b : ℕ) :=
  ∃ V, IsGraphic V ∧ Binary.codimSum U V ≤ b

def output (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (b k : ℕ) (y : Value) :=
  (¬ near U b ∧ y = noResult) ∨ ∃ (p : ℕ) (a c : Fin n → Fin p),
    Binary.codimSum U (tension (ZMod 2) a c) ≤ k ∧ y = withResult (graph a c)

def At (b k : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (output (space A) b k)

def Recovery : Prop := ∀ b, At b (limit b)

def Exact : Prop := At 0 0

def ErrorCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    SP E (fun i ↦ matrix (B i)) →
    SP E (fun i ↦ .idx (Binary.codimSum (space (A i)) (space (B i))))

end GroupOptimization.GeneralDeltaIP.RecoverGraph

import GroupOptimization.DeltaModularIP.Shared.PathTest.PathBasis

/-! # Recovering a nearby graph from a binary matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverGraph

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

end GroupOptimization.DeltaModularIP.Shared.RecoverGraph

end

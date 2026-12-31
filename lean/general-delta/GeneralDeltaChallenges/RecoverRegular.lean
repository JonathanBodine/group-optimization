import GeneralDeltaChallenges.RecoverGraph

/-! # Recovery of regular binary spaces at fixed error -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def width (b : ℕ) := 2 + 2*b

def terminal (b h : ℕ) := max (RecoverGraph.limit b) (max 10 (4*h + 100*width b))

def budget : ℕ → ℕ
  | 0 => 0
  | b+1 => 4 * terminal (b+1) (budget b)

def close (U : Space n) (k : ℕ) (B : Mat n) := Regular (space B) ∧ codimSum U (space B) ≤ k

def output (U : Space n) (b k : ℕ) (y : Value) :=
  (¬ regularCost U ≤ b ∧ y = noResult) ∨
    ∃ B, close U k B ∧ y = withResult (matrix B)

def At (b k : ℕ) := ∃ (q : ICode) (d e : ℕ),
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Runs q d e (r+n) (SignTable.source A) (output (space A) b k)

def Recovery : Prop := ∀ b, At b (budget b)

def TUAt (a k : ℕ) := ∃ (q : ICode) (d e : ℕ),
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)), regularDistance (space A) ≤ a →
    Runs q d e (r+n) (SignTable.source A) fun y ↦
      ∃ (p : ℕ) (M : Matrix (Fin p) (Fin n) ℤ), SignTable.Realizes (rowSpace M) M ∧
        distance (space A) (rowSpace M) ≤ k ∧ y = .integerMatrix M

def Explicit : Prop := ∀ a, TUAt a (budget (2*a))

def Exact : Prop := At 0 0

def ReadTU : Prop := ∀ b k, At (2*b) k → TUAt b k

def ExplicitOfRecovery : Prop := Recovery → Explicit

end GroupOptimization.GeneralDeltaIP.RecoverRegular

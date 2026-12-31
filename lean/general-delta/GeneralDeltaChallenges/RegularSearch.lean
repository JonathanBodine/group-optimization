import GeneralDeltaChallenges.RegularPiece
import GeneralDeltaChallenges.RegularMarks
import GeneralDeltaChallenges.RegularShoreCode

/-! # Testing both comparisons on a shore and finding a smaller-budget region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {h : ℕ} {Y : Finset (Fin n)}

def tries (U : Space n) (b h : ℕ) (S : Finset (Fin n)) (y : Value) :=
  (¬ cheap U b S ∧ y = noResult) ∨
    ∃ B : Mat n, piece U S (h + RecoverRegular.order U S) (space B) ∧ y = withResult (matrix B)

def ready (U : Space n) (b : ℕ) (Y : Finset (Fin n)) :=
  RecoverRegular.order U Y ≤ 6 * width (b+1) ∧ clear U Yᶜ

def stuck (U : Space n) (b : ℕ) :=
  ∀ W, Regular W → codimSum U W ≤ b+1 → ¬ mismatched U W (width (b+1))

def chosen (U : Space n) (b h : ℕ) (Y : Finset (Fin n)) (y : Value) :=
  (stuck U b ∧ y = noResult) ∨
    ∃ S, ∃ B : Mat n, narrow U (width (b+1)) Y S ∧
      piece U S (h + RecoverRegular.order U S) (space B) ∧
      y = withResult (.pair (.mask S) (matrix B))

def answer (U : Space n) (b h : ℕ) (y : Value) :=
  (stuck U b ∧ y = noResult) ∨
    ∃ B, close U (terminal (b+1) h) B ∧ y = withResult (matrix B)

def move (U : Space n) (b h : ℕ) (Y : Finset (Fin n)) (y : Value) :=
  (∃ z, answer U b h z ∧ y = .pair (.bit true) z) ∨
    ∃ R : Finset (Fin n), ready U b R ∧ R.card < Y.card ∧ y = .pair (.bit false) (.mask R)

def query (B : Mat n) (S : Finset (Fin n)) :=
  Value.pair (SignTable.source B) (.mask S)

def property (P : ∀ {n}, Space n → Finset (Fin n) → Value → Prop)
    (pre : ∀ {n}, Space n → Finset (Fin n) → Prop) :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (A : Mat n) (S : Finset (Fin n)), pre (space A) S →
    Runs q d e n (query A S) (P (space A) S)

def Smaller (b h : ℕ) := property (fun U ↦ tries U b h) (fun _ _ ↦ True)

def Selector (b h : ℕ) := property (fun U ↦ chosen U b h)
  (fun U Y ↦ ready U b Y ∧ 6*width (b+1) < Y.card)

def Advance (b h : ℕ) := property (fun U ↦ move U b h) (fun U ↦ ready U b)

def Search (b h : ℕ) := ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (A : Mat n),
  Runs q d e n (SignTable.source A) (answer (space A) b h)

def SmallerStep : Prop := ∀ b h, At b h → Smaller b h

def SelectStep : Prop := ∀ b h, Smaller b h → Selector b h

def AdvanceStep : Prop := ∀ b h, Smaller b h → Selector b h → Advance b h

def SearchStep : Prop := ∀ b h, Advance b h → Search b h

def SearchOfLower : Prop := ∀ b h, At b h → Search b h

end GroupOptimization.GeneralDeltaIP.RecoverRegular

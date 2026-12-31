import GeneralDeltaChallenges.RecoverRegular
import GeneralDeltaChallenges.OddProgram

/-! # Explicit TU comparisons for saturated binary reductions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Saturation

variable {r n : ℕ}

/-- The standard two machine units, column count and integral rows. -/
def capSource (H : Matrix (Fin r) (Fin n) ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (OddPivot.input H)

def comparison (U : Space n) (k : ℕ) (y : Value) :=
  ∃ (p : ℕ) (M : Matrix (Fin p) (Fin n) ℤ),
    SignTable.Realizes (Binary.rowSpace M) M ∧ Binary.distance U (Binary.rowSpace M) ≤ k ∧
    y = .integerMatrix M

/-- The promised regular binary space need not be supplied. -/
def BinaryBridge : Prop :=
  ∀ a : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      (∃ W, Binary.Regular W ∧ Binary.distance (space A) W ≤ a) →
      Runs q d e (r+n) (SignTable.source A) (comparison (space A) (budget (2*a)))

/-- Computing a basis after saturation, allowing redundant or empty input rows. -/
def SaturatedCode : Prop :=
  ∀ (D : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ OddPivot.input (H i)) →
    (∀ i, Cap.AtMost (Cap.rowSpace (H i)) D) →
    ∃ A : ∀ i, Matrix (Fin (overQ (H i)).rank) (Fin (n i)) (ZMod 2),
      SP E (fun i ↦ matrix (A i)) ∧ ∀ i, space (A i) = modTwo (Cap.rowSpace (H i))

/-- Recovery with a prescribed binary distance bound. -/
def Ridge : Prop :=
  ∀ D a : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
      Cap.AtMost (Cap.rowSpace H) D → d₂ (Cap.rowSpace H) ≤ a →
      Runs q d e (r+n) (capSource H)
        (comparison (modTwo (Cap.rowSpace H)) (budget (2*a)))

/-- A fixed cap alone suffices, with the bound depending only on the cap. -/
def FromCap : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ (k : ℕ) (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
      Cap.AtMost (Cap.rowSpace H) D →
      Runs q d e (r+n) (capSource H) (comparison (modTwo (Cap.rowSpace H)) k)

end GroupOptimization.GeneralDeltaIP.RecoverRegular

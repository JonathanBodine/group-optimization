import GeneralDeltaChallenges.Paper3WallSigns
import GeneralDeltaChallenges.Paper2ShortFlag

/-! # A uniform arithmetic machine for the orientation stage of Theorem 3.16(3)

The first integral matrix generates the unsigned gradient space of a
candidate. The second consists of the columns of the original integral
presentation at the chosen step indices in matching order. Both may
have dependent rows. A rejection certifies failure for every orientation.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r h n : ℕ}

def result (A : Matrix (Fin r) (Fin n) ℤ) (H : Matrix (Fin h) (Fin n) ℤ) (v : Value) : Prop :=
  ∃ (ok : Bool) (s : Fin n → Bool),
    v = .pair (.bit ok) (.vec n fun j ↦ .bit (s j)) ∧
    (ok = true ↔ ∃ b, Cap.rowSpace H = (Cap.rowSpace A).map (RationalWall.turn b)) ∧
    (ok = true → Cap.rowSpace H = (Cap.rowSpace A).map (RationalWall.turn s))

def OrientationMachine : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {r h n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (H : Matrix (Fin h) (Fin n) ℤ),
    Runs q d e (r+h+n) (S2.ShortFlag.input A H) (result A H)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

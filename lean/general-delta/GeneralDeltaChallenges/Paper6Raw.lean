import GeneralDeltaChallenges.Paper6NetworkCode

/-! # Clearing arbitrary coherent site rows before the arity reduction -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor Schur PortSign
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Raw (h m n : ℕ) where
  M : Mat ℤ h n
  P : Mat ℤ m n

namespace Raw

variable {h m n : ℕ} (R : Raw h m n)

def data : Value := .pair (RecoverRegular.capSource R.M) (.integerMatrix R.P)

def permits (q : Site m → ℚ) (w : Fin n → ℚ) :=
  w - pin q ᵥ* rat R.P ∈ Cap.rowSpace R.M

structure Ready : Prop where
  tu : R.M.IsTotallyUnimodular
  full : LinearIndependent ℚ (rat R.M).row
  coherent : ∀ x, atom (dependencies (overQ R.M)) x →
    (∃ j, x j = 1) → ∃ a b : Site m, overQ R.P *ᵥ x = root a b

end Raw

def RawCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {h m n : Ω → ℕ}
    {R : ∀ i, Raw (h i) (m i) (n i)},
    BitData src (fun i ↦ (R i).data) → (∀ i, (R i).Ready) →
    ∃ B : ∀ i, Input (h i) (m i) (n i), BitData src (fun i ↦ (B i).data) ∧
      ∀ i, (B i).Ready ∧ ∀ q w, (B i).permits q w ↔ (R i).permits q w

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

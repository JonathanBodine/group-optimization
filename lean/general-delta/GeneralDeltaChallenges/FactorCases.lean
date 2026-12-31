import GeneralDeltaChallenges.HeightScheme

/-! # Pricing a signed factor in a fixed orientation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open GroupSFM GroupSFM.Machine GroupConstrainedIP

/-- The orientation is fixed by the caller. The payload retains both
the frame and the auxiliary signed display. -/
def factor (p : Bool) (q : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ (F : Frame n) (z : Value), F.Valid q ∧ Shore.polar p L = F.space ∧
    Shore.supplied q n F.space z ∧ y = .pair F.encode z

def FactorCases : Prop :=
  (∀ q, priced (factor false q)) → (∀ q, priced (factor true q)) →
    ∀ q, priced (reported q)

end GroupOptimization.GeneralDeltaIP.Terminals

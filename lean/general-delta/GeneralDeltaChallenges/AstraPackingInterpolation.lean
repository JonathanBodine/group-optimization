import GeneralDeltaChallenges.Paper7Interpolation

/-! # Allow every multiplier at least twice the augmented dimension -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

def Price : Prop :=
  ∀ {N h r a B M : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G),
    Fintype.card G ≤ a → 2*(r+1) ≤ M → Splits T W B →
    PricedAt T W γ (M * (a*B * (a*B).factorial))

end GroupOptimization.GeneralDeltaIP.AstraPacking
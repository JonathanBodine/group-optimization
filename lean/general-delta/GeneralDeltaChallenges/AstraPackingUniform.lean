import GeneralDeltaChallenges.Paper7ResidueWidth

/-! # Uniform splitting, rounding and width transfer -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

def Transfer (r d : ℕ) : Prop :=
  ∀ Q : ℕ, 0 < Q → ∀ K : ℝ, 0 < K → ∃ H : ℝ, 0 < H ∧
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → Wide (continuousGains T W) H →
      Wide (convexHull ℝ (sites T W univ Q)) K

def Uniform : Prop :=
  ∀ k d : ℕ, 0 < k → 0 < d →
    (∃ B : ℕ, 0 < B ∧ ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), r ≤ k → BoundedStack T W d →
        Splits T W B ∧ WordCuts T W B) ∧ SmallLift k d ∧ Transfer k d

end GroupOptimization.GeneralDeltaIP.AstraPacking
import GeneralDeltaChallenges.Paper7Rounding
import GeneralDeltaChallenges.Paper7Longest

/-! # The signed-copy test implies the longest-partition test -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

def lattice (T : Matrix (Fin h) (Fin N) ℤ) : Submodule ℤ (Fin N → ℤ) :=
  LinearMap.ker T.mulVecLin

def Copies : Prop :=
  ∀ (r L : ℕ) (ε : ℝ), 0 < r → 0 < L → 0 < ε → ε ≤ 1 →
    ∃ B : ℕ, 0 < B ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), CopyTest T W ε L →
      LongestTest (lattice T) W ε L ∧ LatticeSplits (lattice T) W B ∧
        GraverLength (lattice T) W B

end GroupOptimization.GeneralDeltaIP.AstraPacking
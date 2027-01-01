import GeneralDeltaChallenges.AstraPackingCopies

/-! # Graver length for the joint integer kernel -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

def Graver : Prop :=
  ∀ r d : ℕ, 0 < r → 0 < d →
    ∃ C : ℕ, 0 < C ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), BoundedStack T W d →
      ∀ (x : Fin N → ℤ), ZeroGraver (lattice T) W x →
        ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Parts (lattice T) x f → m ≤ C

end GroupOptimization.GeneralDeltaIP.AstraPacking
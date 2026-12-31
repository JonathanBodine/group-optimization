import GeneralDeltaChallenges.Readings

/-! # Integral column coordinates of signed readings -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

/-- Every nonsingular column basis of a signed reading generates all
of its columns over the integers. -/
def SignedFactor : Prop :=
  ∀ {k n : ℕ} (U : Matrix (Fin k) (Fin n) ℤ), (∀ i, Simple (U i)) →
    ∀ s : Fin k → Fin n, (U.submatrix id s).det ≠ 0 →
      ∃ V : Matrix (Fin k) (Fin n) ℤ, U = U.submatrix id s * V

end GroupOptimization.GeneralDeltaIP.Gain.Reading

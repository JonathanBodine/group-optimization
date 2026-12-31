import GeneralDeltaChallenges.Main

/-! # Bounding a minor that integrally generates its row restriction -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

def ExtendRows : Prop :=
  ∀ {D k : ℕ} (I : Instance), I.Promised D →
    ∀ (f : Fin k → Fin I.m) (s : Fin k → Fin I.n) (V : Matrix (Fin k) (Fin I.n) ℤ),
    I.A.submatrix f id = I.A.submatrix f s * V → (I.A.submatrix f s).det.natAbs ≤ D

end GroupOptimization.GeneralDeltaIP.Gain.Reading

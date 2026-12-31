import GeneralDeltaChallenges.Programs
import GeneralDeltaChallenges.Regularity

/-! # Two independent ingredients of the fixed-bound optimization theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open Matrix

/-- Rational dependencies of the constraints. Labels are rows of the original
matrix, including redundant and zero rows. -/
def Instance.kernel (I : Instance) : Submodule ℚ (Fin I.m → ℚ) :=
  LinearMap.ker (overQ I.A)ᵀ.mulVecLin

/-- Research record 9e0a563e0a7abc2f(2). For fixed D and a, neither the
comparison matrix nor a certificate of the distance promise is input. -/
def DistanceSolverAt (D a : ℕ) : Prop :=
  SolvesOn fun I ↦ I.Promised D ∧ d₂ I.kernel ≤ a

/-- The optimization theorem under a bounded regular distance promise. -/
def DistanceSolver : Prop := ∀ D : ℕ, 1 ≤ D → ∀ a : ℕ, DistanceSolverAt D a

end GroupOptimization.GeneralDeltaIP

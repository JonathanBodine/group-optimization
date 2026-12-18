module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.InequalityData

/-!
# Theorem 1.4. Strictly Δ-modular integer programming
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra

variable {p n : ℕ}

/-- Theorem 1.4 requires full column rank and magnitude Δ for every nonzero maximal minor. Repeated
row indices give determinant zero. -/
def Strict (A : Mat ℤ p n) (Δ : ℕ) : Prop :=
  (overQ A).rank = n ∧
  ∀ I : Fin n → Fin p, (A.submatrix I id).det ≠ 0 →
    (A.submatrix I id).det.natAbs = Δ

end IP

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Theorem 1.4 (Strictly Δ-modular integer programming).
For fixed positive Δ and fixed G, solve (1.2) in deterministic strongly polynomial time when A has
full column rank and every nonzero maximal minor has magnitude Δ. -/
theorem strictModularity (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ p : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : StrictIP.Data, (I.L.G ≃+ G) → Strict I.A Δ →
        Solves p d e I.size I.input I.problem.Correct := by
  sorry

end GroupConstrainedIP

end GroupOptimization

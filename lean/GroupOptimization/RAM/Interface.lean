import GroupOptimization.LP.Core
import GroupOptimization.Minimization.Vectors

/-!
# Register interface for rational linear optimization

The scalar/address RAM uses overlapping output slots. Copy all five
payloads from their specified offsets. The tag selects the meaningful
ones. No conversion of a rational answer to a unary index is required.
-/

namespace GroupOptimization.GroupSFM.Machine

open OAI.Optimization.LinearProgramming

universe w

/-- Status tag, certificate, primal point, dual multiplier, value and ray. -/
def Value.lpResult (m d : ℕ) (s : RAM.State ℚ) : Value :=
  .pair (.idx (s.output.getD 3))
    (.pair (.rats (readVector s 0 m))
      (.pair (.rats (readVector s 0 d))
        (.pair (.rats (readVector s d m))
          (.pair (.rat (s.data (d + m))) (.rats (readVector s d d))))))

/-- One output rule for every LP, including an irrelevant extension to
zero dimensions. It can be fixed before choosing the calling environment. -/
abbrev LPSolver := ∀ {m d : ℕ}, Matrix (Fin m) (Fin d) ℚ →
  (Fin m → ℚ) → (Fin d → ℚ) → RAM.State ℚ

def LPCorrect (solve : LPSolver) : Prop :=
  ∀ {m d : ℕ}, 0 < m → 0 < d → ∀ A : Matrix (Fin m) (Fin d) ℚ,
    ∀ (b : Fin m → ℚ) (c : Fin d → ℚ), OptimizationOutput A b c (solve A b c)

def LPProgram (solve : LPSolver) : Prop :=
  ∀ {Ω : Type w} {E : Env Ω} {m d : Ω → ℕ}
    {A : ∀ u, Matrix (Fin (m u)) (Fin (d u)) ℚ}
    {b : ∀ u, Fin (m u) → ℚ} {c : ∀ u, Fin (d u) → ℚ},
    (∀ u, 0 < m u) → (∀ u, 0 < d u) →
    SP E (fun u ↦ .idx (m u)) → SP E (fun u ↦ .idx (d u)) →
    SP E (fun u ↦ .mat (A u)) → SP E (fun u ↦ .rats (b u)) →
    SP E (fun u ↦ .rats (c u)) →
    SP E (fun u ↦ .lpResult (m u) (d u) (solve (A u) (b u) (c u)))

end GroupOptimization.GroupSFM.Machine

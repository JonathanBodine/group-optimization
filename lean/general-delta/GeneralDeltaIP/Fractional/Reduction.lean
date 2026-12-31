import GeneralDeltaChallenges.Fractional
import TrimodularIP.Reduction.Lineality
import TrimodularIP.Reduction.Window

/-! # Round the inequalities and reverse the objective

All left-hand sides are integral, so rounding down preserves feasibility,
including for negative bounds. The same answer handles minimization after
negating the cost, including an unbounded answer with a direction.
-/

namespace GroupOptimization.GeneralDeltaIP.Fractional.Instance

open Matrix IP Polyhedra TrimodularIP.Lineality TrimodularIP.Short

variable (I : Fractional.Instance)

/-- The matrix and both dimensions stay unchanged. -/
def reduce : TrimodularIP.Instance :=
  ⟨I.m,I.n,I.A,shift I.b.val,reverseCost I.c⟩

theorem feasible_iff (x : Vec ℤ I.n) :
    I.A *ᵥ x ≤ shift I.b.val ↔ I.Feasible x :=
  forall_congr' fun _ ↦ Int.le_floor

theorem correct_iff (a : Answer I.n) :
    I.reduce.Correct a ↔ I.Correct a := by
  cases a <;> simp only [TrimodularIP.Instance.Correct,Correct,Outcome,reduce,
    ← feasible_iff,evaluate_reverse,neg_le_neg_iff,neg_pos] <;> rfl

end GroupOptimization.GeneralDeltaIP.Fractional.Instance

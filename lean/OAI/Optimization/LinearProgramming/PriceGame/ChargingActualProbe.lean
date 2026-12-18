import OAI.Optimization.LinearProgramming.PriceGame.ChargingFeedback
import OAI.Optimization.LinearProgramming.PriceGame.ChargingProbe

/-! # The test of a probe with its actual inherited and pivot child states -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Charging

open Finset States

variable {V I : Type*}

/-- A correct Boolean feedback label has signed gain one; a disagreement has gain minus one. -/
def labelAgreement (h b : Bool) : ℚ := if b = h then 1 else -1

/-- The inherited or pivot shift, on a finite list of active vertices inside the ambient
price space. The returned child price vector is shared across all choices. -/
def trialShift (vertex : V → I) (P y : I → ℚ) (h : Bool) (t : ℚ) : Option V → ℚ
  | none => t
  | some k => pivotShift P y h (vertex k)

/-- The test requires both a legal increase of the shift and the success of the returned
price vector in the indicated child state. On every supported pivot the increase is strict. -/
def actualSuccess (vertex : V → I) (S : I → Prop) (P y : I → ℚ) (h : Bool)
    (t : ℚ) (x : I × Bool → ℚ) (j : Option V) : Prop :=
  t ≤ trialShift vertex P y h t j ∧ childPass S P y h (trialShift vertex P y h t j) x

/-- The two definitions of violated mass in the trial coincide after expressing the
threshold in the original price coordinates. -/
theorem positiveMass_eq_violatedMass [Fintype V] (vertex : V → I) (m : V → ℚ)
    (P y : I → ℚ) (h : Bool) (t : ℚ) :
    positiveMass m (fun v => probeSurplus P y h t (vertex v)) =
      violatedMass m h (fun v => signed h (P (vertex v) - t)) (fun v => y (vertex v)) := by
  classical
  rw [positiveMass, sum_filter, violatedMass, weighted]
  apply sum_congr rfl
  intro v _
  have eq := misses_iff_positive_surplus P y h t (vertex v)
  by_cases hit : 0 < probeSurplus P y h t (vertex v)
  · simp [hit, eq.mpr hit]
  · have hm : misses h (signed h (P (vertex v) - t)) (y (vertex v)) = false := by
      cases hm : misses h (signed h (P (vertex v) - t)) (y (vertex v)) with
      | false => rfl
      | true => exact (hit (eq.mp hm)).elim
    simp [hit, hm]

end Charging
end PriceGame
end LinearProgramming
end Optimization
end OAI

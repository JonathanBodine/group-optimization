import TrimodularIP.Algorithm.QueryPlan

namespace GroupOptimization.TrimodularIP.UnitBox.QueryPlan

variable {Q P A B : Type}

/-- Number of questions asked along the path taken by `run`. -/
def count : QueryPlan Q A → (Q → Bool) → ℕ
  | .done _, _ => 0
  | .ask q k, answer => (k (answer q)).count answer + 1

theorem count_le_depth (p : QueryPlan Q A) (answer : Q → Bool) :
    p.count answer ≤ p.depth := by
  induction p with
  | done => exact le_rfl
  | ask q k ih =>
    rw [count, depth]
    cases answer q
    · exact Nat.succ_le_succ ((ih false).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ih true).trans (le_max_right _ _))

theorem count_chain (p : QueryPlan Q A) (label : Q → P) (next : A → QueryPlan P B)
    (answer : P → Bool) :
    (p.chain label next).count answer =
      p.count (fun q ↦ answer (label q)) + (next (p.run (fun q ↦ answer (label q)))).count answer := by
  induction p with
  | done => simp only [chain, count, run, zero_add]
  | ask q k ih =>
    simp only [chain, count, run]
    rw [ih (answer (label q)), Nat.add_right_comm]

end GroupOptimization.TrimodularIP.UnitBox.QueryPlan

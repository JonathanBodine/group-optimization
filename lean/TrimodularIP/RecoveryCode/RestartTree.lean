import TrimodularIP.RecoveryCode.Transition

/-! # Threshold query tree for the doubling schedule of Theorem 3.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

/-- Start at trial 2^(j+1) with a budget of fuel trials. An infeasibility
reply is a completed answer. Only a failed recovery causes a restart. -/
def orderedSeries {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n) :
    ℕ → ℕ → QueryPlan (ℕ × UnitBox (Fin m) n × ℤ) (Option Value)
  | 0, _ => .done none
  | fuel+1, j =>
    (orderedTrialPlan X w).chain (fun p ↦ (2^(j+1), p)) fun r ↦
      match r.map planAnswer with
      | some v => .done (some v)
      | none => orderedSeries X w fuel (j+1)

namespace Driver

variable (D : Driver) (J : Search)

def replies (p : ℕ × UnitBox (Fin J.m) J.n × ℤ) : Bool :=
  D.test p.2.1 J.w p.2.2 p.1

theorem series_run (fuel j : ℕ) :
    (orderedSeries J.X J.w (fuel+1) j).run (D.replies J) =
      match ((orderedTrialPlan J.X J.w).run
          (fun p ↦ D.test p.1 J.w p.2 (2^(j+1)))).map planAnswer with
      | some v => some v
      | none => (orderedSeries J.X J.w fuel (j+1)).run (D.replies J) := by
  rw [orderedSeries, QueryPlan.run_chain]
  simp only [replies]
  split <;> rfl

theorem series_count (fuel j : ℕ) :
    (orderedSeries J.X J.w (fuel+1) j).count (D.replies J) =
      (orderedTrialPlan J.X J.w).count (fun p ↦ D.test p.1 J.w p.2 (2^(j+1))) +
      match ((orderedTrialPlan J.X J.w).run
          (fun p ↦ D.test p.1 J.w p.2 (2^(j+1)))).map planAnswer with
      | some _ => 0
      | none => (orderedSeries J.X J.w fuel (j+1)).count (D.replies J) := by
  rw [orderedSeries, QueryPlan.count_chain]
  simp only [replies]
  split <;> rfl

theorem frozen {i : ℕ} (h : (D.history J i).halted = true) (k : ℕ) :
    D.history J (i+k) = D.history J i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, history, ih, step, ite_eq_left h]

end Driver
end GroupOptimization.TrimodularIP.UnitBox.Recovery

import TrimodularIP.Algorithm.TrialPlan
import TrimodularIP.Algorithm.PlanCount
import TrimodularIP.Algorithm.Double

/-!
# Theorem 3.6, the complete count including restarts

The tree is chosen before the test procedure, the replies, and the
unknown weight bound. Its outer fuel uses only the row count. Along
each valid path the final successful trial occurs by the earlier of
the structural and row-count ceilings.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- A question records the trial parameter, box and threshold in that order. -/
def replies (test : UnitBox ι n → ℤ → ℕ → Bool) (q : ℕ × UnitBox ι n × ℤ) : Bool :=
  test q.2.1 q.2.2 q.1

/-- Start with exponent j and attempt up to k trials, stopping at the
first answer. Exhaustion yields outer none, distinct from infeasibility. -/
def seriesPlan (X : UnitBox ι n) (ℓ : Fin n → ℤ) :
    ℕ → ℕ → QueryPlan (ℕ × UnitBox ι n × ℤ) (Option (Option (Fin n → ℤ)))
  | 0, _ => .done none
  | k + 1, j =>
    (X.trialPlan ℓ).chain (fun q ↦ (2 ^ j,q)) fun result ↦
      match result with
      | some answer => .done (some answer)
      | none => seriesPlan X ℓ k (j + 1)

variable {X : UnitBox ι n} {ℓ : Fin n → ℤ}
  {test : UnitBox ι n → ℤ → ℕ → Bool} {k : ℕ} {o : Option (Fin n → ℤ)}

theorem seriesPlan_depth (X : UnitBox ι n) (ℓ : Fin n → ℤ) (fuel j : ℕ) :
    (X.seriesPlan ℓ fuel j).depth ≤ fuel * X.trialBudget ℓ := by
  induction fuel generalizing j with
  | zero => simp [seriesPlan, QueryPlan.depth]
  | succ fuel ih =>
    rw [seriesPlan, Nat.succ_mul, Nat.add_comm (fuel * X.trialBudget ℓ)]
    refine (QueryPlan.depth_chain _ _ _ (m := fuel * X.trialBudget ℓ) ?_).trans
      (Nat.add_le_add (trialPlan_depth _ _) le_rfl)
    intro result
    cases result with
    | none => exact ih (j + 1)
    | some => exact Nat.zero_le _

theorem Runs.series (g : Runs test X ℓ k o) (fuel j : ℕ)
    (hj : 0 < j) (hj' : j ≤ k) (hf : k < j + fuel) :
    (X.seriesPlan ℓ fuel j).run (replies test) = some o ∧
    (X.seriesPlan ℓ fuel j).count (replies test) ≤ (k + 1 - j) * X.trialBudget ℓ := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    have step : (X.trialPlan ℓ).run (fun q ↦ replies test (2 ^ j,q)) =
        trial test ℓ X (2 ^ j) := trialPlan_run X ℓ test (2 ^ j)
    have cost := ((X.trialPlan ℓ).count_le_depth
      (fun q ↦ replies test (2 ^ j,q))).trans (trialPlan_depth X ℓ)
    simp only [seriesPlan, QueryPlan.run_chain, QueryPlan.count_chain, step]
    rcases hj'.eq_or_lt with rfl | hjk
    · rw [g.final, show j + 1 - j = 1 by omega, one_mul]
      exact ⟨rfl, cost⟩
    · rw [g.earlier j hj hjk]
      obtain ⟨hout, hc⟩ := ih (j + 1) (by omega) hjk (by omega)
      rw [show k + 1 - j = 1 + (k + 1 - (j + 1)) by omega, add_mul, one_mul]
      exact ⟨hout,Nat.add_le_add cost hc⟩

theorem Runs.row_bound (h : X.Admissible) (hq : GoodTest ℓ test)
    (hm : WeightOfChargedCircuits) (g : Runs test X ℓ k o) :
    k ≤ Nat.clog 2 (max 2 (Nat.card ι)) := by
  by_contra! he
  obtain ⟨y,hy⟩ := trial_at_row_bound h hq hm
  rw [g.earlier _ (Nat.clog_pos (by decide) (le_max_left 2 (Nat.card ι))) he] at hy
  contradiction

/-- A single tree for each box and objective realizes the paper's adaptivity.
Every good threshold procedure and every valid structural bound may be
substituted afterwards. The bound counts the questions actually asked. -/
theorem countedOptimization (h : X.Admissible) (ℓ : Fin n → ℤ)
    (hm : WeightOfChargedCircuits) (hq : GoodTest ℓ test) :
    let plan := X.seriesPlan ℓ (Nat.clog 2 (max 2 (Nat.card ι))) 1
    ∃ k o, Runs test X ℓ k o ∧ plan.run (replies test) = some o ∧ X.Optimum ℓ o ∧
      plan.count (replies test) ≤ k * X.trialBudget ℓ ∧
      ∀ R, 2 ≤ R → WeightBoundAt R →
        k ≤ min (Nat.clog 2 R) (Nat.clog 2 (max 2 (Nat.card ι))) ∧
        ∀ j, 0 < j → j ≤ k → 2^j < 2*R := by
  obtain ⟨k,o,g⟩ := run_exists h hq hm
  have hk := g.row_bound h hq hm
  obtain ⟨ho,hc⟩ := g.series (Nat.clog 2 (max 2 (Nat.card ι))) 1
    (by decide) g.positive (by omega)
  refine ⟨k,o,g,ho,trial_sound h hq g.final,by simpa using hc,fun R hR hw ↦ ?_⟩
  obtain ⟨bound,steps⟩ := g.bounds h hq hR hw
  exact ⟨le_min bound hk,steps⟩

/-- The explicit threshold bound in the proof of Theorem 3.6, with B*
as printed in the manuscript. The plan has no R parameter. -/
theorem thresholdCalls (h : X.Admissible) (ℓ : Fin n → ℤ)
    (hq : GoodTest ℓ test) {R : ℕ} (hR : 2 ≤ R) (hr : WeightBoundAt R) :
    let plan := X.seriesPlan ℓ (Nat.clog 2 (max 2 (Nat.card ι))) 1
    ∃ o, plan.run (replies test) = some o ∧ X.Optimum ℓ o ∧
      plan.count (replies test) ≤ Nat.clog 2 R *
        (1 + Nat.clog 2 (2 * X.objectiveBound ℓ + 1) + Fintype.card ι) := by
  obtain ⟨k,o,_,ho,hopt,hc,hk⟩ := countedOptimization h ℓ ⟨R,hR,hr⟩ hq
  exact ⟨o,ho,hopt,hc.trans (Nat.mul_le_mul_right _
    ((hk R hR hr).1.trans (min_le_left _ _)))⟩

end GroupOptimization.TrimodularIP.UnitBox

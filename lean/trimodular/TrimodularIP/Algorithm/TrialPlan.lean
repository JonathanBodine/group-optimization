import TrimodularIP.Algorithm.BisectPlan
import TrimodularIP.Algorithm.FixPlan
import TrimodularIP.Algorithm.Trial

/-!
# Theorem 3.6, Steps 1–4 as a binary decision tree

The questions are pairs of a box and a threshold. The trial parameter
stays fixed while this tree runs. Even adversarial answers cannot increase
the number of questions beyond the initial test, bisection and row fixing.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The number of calls in a trial is bounded by this quantity even when
the objective bound is zero or the box has no rows. -/
def trialBudget (X : UnitBox ι n) (ℓ : Fin n → ℤ) : ℕ :=
  1 + Nat.clog 2 (2 * X.objectiveBound ℓ + 1) + Fintype.card ι

def trialPlan (X : UnitBox ι n) (ℓ : Fin n → ℤ) :
    QueryPlan (UnitBox ι n × ℤ) (Option (Option (Fin n → ℤ))) :=
  .ask (X, -(X.objectiveBound ℓ : ℤ)) fun yes ↦
    if yes then
      (X.trialValuePlan ℓ).chain (fun t ↦ (X,t)) fun t ↦
        X.fixAllPlan.chain (fun Y ↦ (Y,t)) fun Y ↦ .done ((X.checkBits Y ℓ t).map some)
    else .done (some none)

theorem trialPlan_run (X : UnitBox ι n) (ℓ : Fin n → ℤ)
    (test : UnitBox ι n → ℤ → ℕ → Bool) (T : ℕ) :
    (X.trialPlan ℓ).run (fun q ↦ test q.1 q.2 T) = trial test ℓ X T := by
  rw [trialPlan, QueryPlan.run, trial]
  split
  · rw [QueryPlan.run_chain, trialValuePlan_run, QueryPlan.run_chain, fixAllPlan_run]
    rfl
  · rfl

theorem trialPlan_depth (X : UnitBox ι n) (ℓ : Fin n → ℤ) :
    (X.trialPlan ℓ).depth ≤ X.trialBudget ℓ := by
  rw [trialPlan, QueryPlan.depth]
  simp only [Bool.false_eq_true, ite_false, ite_true, QueryPlan.depth, max_eq_right (Nat.zero_le _)]
  unfold trialBudget
  rw [show 1 + Nat.clog 2 (2 * X.objectiveBound ℓ + 1) + Fintype.card ι =
      Nat.clog 2 (2 * X.objectiveBound ℓ + 1) + Fintype.card ι + 1 by omega]
  apply Nat.succ_le_succ
  refine (QueryPlan.depth_chain _ _ _ (m := Fintype.card ι) ?_).trans
    (Nat.add_le_add (trialValuePlan_depth X ℓ) le_rfl)
  intro t
  refine (QueryPlan.depth_chain _ _ _ (m := 0) (fun Y ↦ le_rfl)).trans ?_
  simpa using fixAllPlan_depth X

end GroupOptimization.TrimodularIP.UnitBox

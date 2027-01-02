import TrimodularIP.RecoveryCode.CandidateMatch
import TrimodularIP.RecoveryCode.FixMatch
import TrimodularIP.RecoveryCode.BisectMatch

/-! # Agreement of the timed trial with the ordered decision tree

For the Cramer endpoints, the timed program realizes the same trial
on every reply path, even before the trial bound is sufficient for exact
positive answers. Restarting leaves the output register unspecified.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n T k : ℕ} {X : UnitBox (Fin m) n} {w : Vec ℤ n} {a b : ℤ} {q : Tester}

def planAnswer : Option (Vec ℤ n) → Value
  | none => noResult
  | some x => withResult (.integerVector x)

def MatchesPlan (q : Tester) (X : UnitBox (Fin m) n) (w : Vec ℤ n) (T : ℕ)
    (a b : ℤ) (stop : Bool) (out : Value) : Prop :=
  a = -(X.objectiveBound w : ℤ) → b = (X.objectiveBound w : ℤ) + 1 →
    ((orderedTrialPlan X w).run (fun p ↦ q p.1 w p.2 T)).map planAnswer =
      if stop then some out else none

theorem MatchesPlan.rejected (ha : ¬ q X w a T = true) :
    MatchesPlan q X w T a b true noResult := by
  intro hlo _
  subst a
  rw [orderedTrialPlan_run,ite_eq_right ha]
  rfl

theorem MatchesPlan.checked (hw : Window X w a b k)
    (ha : q X w a T = true)
    {z : ℤ} (hz : z = threshold q X w T a b k)
    (h : Fixing w z T X (stage q X w z T m))
    (hy : ∀ i, i ∈ (stage q X w z T m).fixed) :
    MatchesPlan q X w T a b
      (decide (consistent (stage q X w z T m) w z (candidate h.valid)))
      (withResult (.integerVector (candidate h.valid))) := by
  intro hlo hhi
  subst a b
  have hk : 2 * X.objectiveBound w + 1 ≤ 2^k := by
    have he := hw.length
    rw [show (X.objectiveBound w : ℤ) + 1 - (-(X.objectiveBound w : ℤ)) =
      ((2 * X.objectiveBound w + 1 : ℕ) : ℤ) by omega] at he
    exact_mod_cast he
  have ht : z = X.trialValue w (fun b ↦ q X w b T) :=
    hz.trans (interval_trialValue X w _ hk)
  rw [orderedTrialPlan_run,ite_eq_left ha]
  dsimp only
  rw [← ht,checkBits_candidate h hy]
  split <;> rename_i eh <;> simp [eh,planAnswer]

end GroupOptimization.TrimodularIP.UnitBox.Recovery

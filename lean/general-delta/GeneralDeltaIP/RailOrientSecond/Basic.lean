import GeneralDeltaIP.RailPlanFinish.Results
import GeneralDeltaIP.RailsOrder.Results
import GeneralDeltaIP.RailsSides.Results
import GeneralDeltaChallenges.RailOrient

/-! # The second rail can run in either prescribed direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

theorem transformInvol (rev : Bool) : Involutive (transform (m := m) rev) := by
  intro i
  cases rev <;> simp [transform]

private theorem atSample {P : J → Bits (Rim n)} (q : Pattern P h (p*4))
    (rev : Bool) (i : Fin p) :
    Positions (fun j ↦ q.gaps (transform rev (item i j))) (q.diag - eraser q rev)
      (q.low - q.high) := by
  refine ⟨fun _ ↦ q.distinct _,?_,?_⟩
  · intro j k ne a b
    have neq : transform rev (item i j) ≠ transform rev (item i k) := by
      intro e
      exact ne (congrArg Prod.snd (finProdFinEquiv.injective ((transformInvol rev).injective e)))
    rcases neq.lt_or_gt with e | e
    · exact q.ordered.apart _ _ e a b
    · exact (q.ordered.apart _ _ e b a).symm
  · intro j a b he
    let z := transform rev (item i j)
    change ends q.gaps z a = ends q.gaps z b at he
    have all (u) : ends q.gaps u a = ends q.gaps u b := by
      refine le_antisymm (le_of_not_gt fun lt ↦ ?_) (le_of_not_gt fun lt ↦ ?_)
      · exact ((q.ordered.atOne u z b a).mp lt).ne he.symm
      · exact ((q.ordered.atOne u z a b).mp lt).ne he
    have d : q.diag a = q.diag b := by
      rw [← congrFun (q.constant.1 z) ()]
      exact congrArg (P (q.row z)) he
    have pair := q.constant.2 (item i 0) (item i 1)
      (by simp [item,Fin.lt_def,finProdFinEquiv])
    have high : q.high a = q.high b := by
      rw [← congrFun pair.1 ()]
      exact congrArg (P (q.row (item i 0))) (all _)
    have low : q.low a = q.low b := by
      rw [← congrFun pair.2 ()]
      exact congrArg (P (q.row (item i 1))) (all _)
    cases rev <;> simp [eraser,d,high,low]

theorem secondaryOf (flip : Reverse) (pass : Propagate) : Secondary := by
  intro J n h p P q pos dir
  have size : 3 ≤ p*4 := by omega
  let v := ends q.gaps
  let i : Fin p := ⟨0,pos⟩
  obtain ⟨a,k,make⟩ := RailPlan.bottom (together v) _ _ _ (cohorts v size q.ordered).1
    (fun b x ↦ endpoints _ (by omega) q.ordered b x false) q.change
  let rev := decide (forward v (a,false) ≠ dir)
  obtain ⟨order,same,direction⟩ := flip v size q.ordered rev
  have face : forward (sampleCol q rev) (a,false) = dir := by
    rw [show sampleCol q rev = reverse v rev from rfl,direction]
    unfold rev
    cases dir <;> cases forward v (a,false) <;> decide
  obtain ⟨u,located,ordered,solves⟩ := make rev _ (atSample q rev i)
  refine ⟨k,rev,(a,false),u,order,face,?_,solves,pass _ order i _ _ ?_⟩
  · rw [show sampleCol q rev = reverse v rev from rfl,same]
    exact located
  · intro j l lt
    have ascending : StrictMono (group (sampleCol q rev) i ∘ u.target) := ordered
    generalize eq : dir = b
    cases b
    · exact ascending (show l.rev < j.rev by simpa using lt)
    · exact ascending lt

end GroupOptimization.GeneralDeltaIP.RailOrder

import GeneralDeltaChallenges.MatesLift
import GeneralDeltaIP.MatesBase.Results

/-! # Lifting a map on primary terminals to their matched partners -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Signal
open scoped Classical

theorem lifting : Lifting := by
  intro n m b M N B D e order tag
  let rep (i : Label n) : First M := ⟨home M i,(homeSpec M i).1⟩
  let g (i : Label n) :=
    if primary M i then (e (rep i)).val else N.mate (e (rep i)).val
  have first (i : First M) : g i.val = (e i).val := by
    have eq : rep i.val = i := Subtype.ext ((homeSpec M _).2.2.mpr i.property)
    simp [g,i.property,eq]
  have respect (i : Label n) : g (M.mate i) = N.mate (g i) := by
    have eq : rep (M.mate i) = rep i := Subtype.ext (homeSpec M i).2.1
    by_cases h : primary M i <;> simp [g,eq,(firstSide M).1 i,h,N.twice _]
  refine ⟨g,⟨?_,?_,respect,?_,?_⟩,first⟩
  · intro i
    by_cases h : primary M i <;>
      simp [g,h,(firstSide N).1,(e (rep i)).property]
  · intro i j hi hj lt
    rw [first ⟨i,hi⟩,first ⟨j,hj⟩]
    exact order _ _ lt
  · intro i
    by_cases h : primary M i
    · rw [first ⟨i,h⟩]
      exact congrArg Prod.fst (tag ⟨i,h⟩)
    let j : First M := ⟨M.mate i,(firstSide M).1 i |>.mpr h⟩
    have eq : M.mate j.val = i := M.twice i
    rw [← eq,respect,first]
    exact congrArg (fun p ↦ p.2.1) (tag j)
  intro i hi
  let j : First M := ⟨i,hi.1⟩
  rw [first j]
  have eq : decide (starts M i) = decide (starts N (e j).val) :=
    congrArg (fun p ↦ p.2.2) (tag j)
  exact of_decide_eq_true (eq.symm.trans (decide_eq_true hi))

end GroupOptimization.GeneralDeltaIP.Mates

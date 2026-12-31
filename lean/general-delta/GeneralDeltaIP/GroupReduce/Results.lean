import GeneralDeltaIP.GroupReduce.Section
import GeneralDeltaIP.GroupReduce.Zero
import GeneralDeltaChallenges.RelationReduction
import GeneralDeltaIP.GroupChoice.Results
import GeneralDeltaIP.GroupActive.Results
import GeneralDeltaIP.GroupSplit.Results
import GeneralDeltaIP.GroupCopies.Results

/-! # Reduction to faithful relations with a fully active grouped section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem activeReduction : ActiveReduction := by
  intro activeCase E M _ _ T s r even faith mx
  by_cases pos : 0 < s
  · obtain ⟨I,inst,L,g,C,grp,maximal⟩ := chooseGroups T s r mx pos
    obtain ⟨H,dis,split,act,small⟩ := detach_marks even mx grp maximal
    have sec : Section T (center T H) := ⟨H,rfl⟩
    have le := disjoint_pin grp.le dis
    exact splitOff T L s r g C grp H dis split small _ (activeCase _ L s r g C
      (fun x hx ↦ even x (sec.le hx)) (faith.mono sec.le) (mx.between grp le sec) pos
      (grp.between le sec.le) act)
  have z : s = 0 := by omega
  subst s
  exact ⟨T,le_rfl,Nat.le_add_right _ _,zero_pair even mx⟩

theorem reduction : Reduction := fun full ↦
  addCopies (activeReduction (dropInactive full))

end GroupOptimization.GeneralDeltaIP.Relations

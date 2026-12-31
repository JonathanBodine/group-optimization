import GeneralDeltaChallenges.TimeSheets
import GeneralDeltaIP.ClipMinimal.Results
import GeneralDeltaIP.TimeCuts.Results
import GeneralDeltaIP.CriticalLift.Sites

/-! # Relative minimality survives passage to each strict time side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

theorem twoCuts : TwoCuts := @timeCuts

theorem sideMinimal : SideMinimal := by
  intro V D H G u n P t min b
  constructor
  · intro x hx hm
    have h := t.node x
    cases b <;> simp only [side, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, tin, tout,
      mate_twice] at hx hm <;> unfold tin tout at h <;> omega
  cases b
  · apply prefixMinimal P (side u false) min
    intro x y a h
    exact (t.step a).trans_lt ((t.node y).trans_lt (show tout u y < 0 from h))
  apply suffixMinimal P (side u true) min
  intro x y a h
  exact (show 0 < tin u x from h).trans_le ((t.node x).trans (t.step a))

end GroupOptimization.GeneralDeltaIP.Flow

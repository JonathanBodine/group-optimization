import GeneralDeltaIP.PotentialStep.Sheets
import GeneralDeltaIP.PartPinning.Results

/-!
# Joint induction on negative packing

At packing zero, regularity supplies both conclusions. Otherwise
the preceding lifting theorem on bounded-distance potentials gives
splitting on all potentials. Applying the sheet argument to these
splittings supplies the next lifting theorem.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

theorem potentialReduction : PotentialReduction := by
  intro reg copy pin q a d hd
  induction q with
  | zero =>
    constructor
    · refine pinnedSplitting (AnyRadius 0) (copy 0) ?_ a d hd
      intro c
      refine ⟨0,?_⟩
      intro N h m T fit z hz f part A size
      refine ⟨∅,by simp,?_⟩
      intro σ hs
      have oriented : Fits (AnyRadius 0) (signedCols T σ) := copy 0 T fit σ hs id
        Function.surjective_id
      obtain ⟨_,wire⟩ := wired_of_any oriented
      exact reg _ (wire.restrict _)
    intro A
    obtain ⟨ε,L,he,hL,round⟩ := regularLift a d hd
    exact ⟨ε,L,he,hL,fun T W rank frame fit ↦
      round T W rank frame (reg T (wired_of_fit fit))⟩
  | succ q ih =>
    have split : ClassSplitting (AnyRadius (q+1)) a d := by
      refine pinnedReduction _ _ _ (copy _) ?_
      intro c
      obtain ⟨A,step⟩ := pin q c
      exact ⟨Potential q A,step,ih.2 A⟩
    exact ⟨split,fun A ↦ potentialStep q A a d hd split (ih.2 A)⟩

end GroupOptimization.GeneralDeltaIP.Gain

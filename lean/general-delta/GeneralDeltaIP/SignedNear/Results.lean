import GeneralDeltaChallenges.SignedNear
import GeneralDeltaIP.ReadingProgram.Results
import GeneralDeltaIP.WingSpace.Results

/-! # Applying mixed splitting to a pure signed display

Take the private block to be empty. The regularity certificate for
that block is already part of the wiring representation.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

private theorem asMixed {N q : ℕ} {X : Submodule ℚ (Fin N → ℚ)}
    (h : PureAny q N X) : Mixed 0 q N X := by
  obtain ⟨r,k,T,space,wire⟩ := h
  refine ⟨k,T,space,∅,?_,?_,r,pureRestriction q r T ⟨k,T,rfl,wire⟩ _⟩
  · intro x _
    simp
    exact mulVec_zero _
  obtain ⟨V,_,D,rep,_,_⟩ := wire
  exact wingRegular 0 _ _ rep.2.1

theorem signedNear : SignedNear := by
  intro D g k pos
  exact displayTransfer (supplied D) (Mixed 0 (Nat.log 2 D)) D pos
    (fun N X z h ↦ asMixed (pure D N X z h))
    (mixedSplitting 0 (Nat.log 2 D)) (program D) g k

end GroupOptimization.GeneralDeltaIP.Gain.Reading

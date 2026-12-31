import GeneralDeltaIP.SquareTestDual.Results
import GeneralDeltaIP.SquareTestFaces.Results
import GeneralDeltaIP.SquareTestGround.Results
import GeneralDeltaIP.SquareTestChanges.Results
import GeneralDeltaIP.SquareTestRecover.Results
import GeneralDeltaIP.PrefixBound.Results

/-! # The spoke test follows from the perimeter alternative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

theorem faces : Faces := facesOf duality

theorem prepared : Prepared :=
  fun M ↦ inheritFlags _ _ (ground M) _

theorem topChanges : TopChanges := topChangesOf PrefixTest.withPrefixes

theorem spokesOfPerimeter : SpokesOfPerimeter := by
  intro perimeter k
  obtain ⟨b,test⟩ := perimeter k
  refine ⟨b+PrefixTest.exceptions b+2,?_⟩
  intro J _ n M low
  cases n with
  | zero =>
    refine ⟨⊥,by simp,fun j _ ↦ ⟨0,zero_mem _,?_⟩⟩
    exact le_trans (Set.ncard_le_card _) (by simp)
  | succ n =>
    have present := (recoverTop M).1
    exact restoreEnds M (topChanges (prepare M) present (test _ (prepared M low)))

end GroupOptimization.GeneralDeltaIP.SquareTest

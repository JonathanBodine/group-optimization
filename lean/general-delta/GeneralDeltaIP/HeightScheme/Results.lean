import GeneralDeltaIP.HeightScheme.Choices
import GeneralDeltaIP.HeightCopies.Results
import GeneralDeltaIP.HeightDisplay.Results
import GeneralDeltaIP.HeightBound.Results
import GeneralDeltaIP.FlexScheme.Results
import GeneralDeltaIP.TreeLaws.Results

/-! # Conformal gain splitting on every product returned by the comparison

The flexible factor is the kernel of equations defining a signed
potential space with private rows. The other orientation is handled
by zero pins on the private flow blocks. Only the two base pricing
programs for one factor remain as algorithmic inputs.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

theorem privateFlex : PrivateFlex :=
  fun q H a d ↦ schemeFlex _ q a d (choices q H d)

theorem privateFamily : PrivateFamily := by
  intro q
  refine ⟨copies q,restriction q,fun c ↦ ?_⟩
  obtain ⟨H,pass⟩ := heights q c
  exact ⟨_,sign q H,pass,fun a d _ ↦ privateFlex q H a d⟩

theorem dualCase : DualCase :=
  fun q ↦ ⟨_,privateFamily q,fun F ok ↦ display F ok⟩

theorem signedSplitting : SignedSplitting := bothCases dualCase

theorem solverReduction : SolverReduction := priceReduction dualCase

end GroupOptimization.GeneralDeltaIP.Terrain

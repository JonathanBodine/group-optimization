import GeneralDeltaChallenges.Paper3Boundary
import GeneralDeltaIP.LaminarCollapse.Results
import GeneralDeltaIP.CyclicSample.Results
import GeneralDeltaIP.InterpolationUniform.Results
import GeneralDeltaIP.InterpolationTranspose.Results
import GeneralDeltaIP.SquareTestFinish.Results

/-!
# Exclusion, minimal swaps and the common grid threshold
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Boundary

open PairRepair Interpolation Matrix SquareTest CyclicTest WallGraph


theorem tripleExclusion : TripleExclusion := by
  intro H pos
  obtain ⟨C,_,works⟩ := Laminar.matrixExclusion H pos
  refine ⟨C,?_⟩
  intro I J _ _ P avoid
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨P,?_,by rw [sub_self, Matrix.rank_zero]; omega⟩
    exact fun i _ j _ ↦ .inl (fun x ↦ isEmptyElim x)
  | inr h => exact works P avoid

theorem coordinatesExist : CoordinatesExist := by
  intro L E I _ R H indep
  have inj : Injective R.vecMulLinear := Matrix.vecMul_injective_iff.mpr indep
  obtain ⟨f,eq⟩ := LinearMap.exists_leftInverse_of_injective R.vecMulLinear
    (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨H.vecMulLinear.comp f,by rw [LinearMap.comp_assoc,eq,LinearMap.comp_id]⟩

theorem basisInterpolation : BasisInterpolation := by
  intro c
  refine ⟨pivotBound c,?_⟩
  intro E _ d W Y
  exact Interpolation.uniform W Y (derivative d) c
    (transposeRank _ _ (cyclicTranspose d).1 (cyclicReading d).2.1)

theorem gridBound : GridBound := by
  intro k
  obtain ⟨b,b1⟩ := SquareTest.perimeter k
  obtain ⟨c,c1⟩ := SquareTest.spokes k
  refine ⟨b+c,?_⟩
  intro J _ n
  constructor
  · intro P cost
    rcases b1 P cost with ⟨F,rank,wt⟩|⟨Q,nest,rank⟩
    · exact .inl ⟨F,by omega,wt⟩
    · exact .inr ⟨Q,nest,by omega⟩
  intro M cost
  obtain ⟨F,rank,wt⟩ := c1 M cost
  exact ⟨F,by omega,wt⟩

end Boundary

end GroupOptimization.GeneralDeltaIP.Paper.S3

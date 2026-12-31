import GeneralDeltaChallenges.LinkedSpoke
import GeneralDeltaIP.ExteriorLevels.Results
import GeneralDeltaIP.SquareTestFinish.Results

/-! # Bounding every basis of a spoked exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

theorem spokeTablesOf (capture : Observe) (eq : PadTest) (recover : Restore) :
    SpokeTables := by
  intro k
  obtain ⟨c,testSpokes⟩ := SquareTest.spokes k
  refine ⟨c+1,?_⟩
  intro E M _ _ n T j inj free small
  obtain ⟨_,_,faithful⟩ := coeffBasics T Set.univ
  simp only [coeff,Set.compl_univ,Set.image_empty,cut_empty] at faithful
  obtain ⟨H,graph,_⟩ :=
    mapCorrection ⊥ 0 (dual T) (dual T) _ le_rfl le_rfl (faithful free)
  rw [graph,chartTable]
  intro D _ v rows
  let f := H ∘ v ∘ (Subtype.val : D → E)
  have sub : Set.range (Subtype.val : D → E) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact i.property
  have seen : observe T D Subtype.val = table f :=
    observation T _ H D v Subtype.val graph rows sub
  have part := capture T (axle j) spokeGrid D Subtype.val f seen
  rw [eq] at part
  have test := testSpokes _ (inheritFlags _ _ part k small)
  obtain ⟨F,rk,edit⟩ := recover j f inj test
  exact ⟨F,rk,fun i hi ↦ edit ⟨i,hi⟩ trivial⟩

theorem spokeRepairOf (tables : SpokeTables) : SpokeRepair := by
  intro k
  obtain ⟨c,tests⟩ := tables k
  refine ⟨repairCost (3*c),?_⟩
  intro E M _ _ n T j inj inv free small
  obtain ⟨_,even,faithful⟩ := coeffBasics T Set.univ
  simp only [coeff,Set.compl_univ,Set.image_empty,cut_empty] at even faithful
  exact tableRepair _ _ (faithful free) (even inv) (tests T j inj free small)

end GroupOptimization.GeneralDeltaIP.LinkedTest

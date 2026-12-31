import GeneralDeltaChallenges.ExteriorCost
import GeneralDeltaIP.LaminarConverse.Results
import GeneralDeltaIP.CyclicOrder.Results
import GeneralDeltaIP.InterpolationTranspose.Results

/-! # Reading absolute repair costs in the full coordinate chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Binary Matrix Relations PairRepair Interpolation CyclicTest
open scoped Classical

variable {J M : Type}

private def unitRow (j : J) : Bits J := Pi.single j 1

private theorem identity_chart : IdentityRows ⊤ Set.univ (unitRow (J := J)) := by
  refine ⟨⟨fun z _ hz ↦ funext fun j ↦ hz j trivial,fun y ↦ ⟨y,trivial,fun _ _ ↦ rfl⟩⟩,?_⟩
  intro i _
  exact ⟨trivial,fun j _ ↦ by simp [unitRow,Pi.single_apply]⟩

variable [Fintype J]

private theorem recover_rows (f : J → Bits M) : rowMap f ∘ unitRow = f := by
  funext j i
  change (Pi.single j 1 : Bits J) ⬝ᵥ (fun k ↦ f k i) = f j i
  rw [single_dotProduct,one_mul]

theorem vertexCost : VertexCost := by
  intro J M _ _ f e rep
  rw [table,dual_dual] at rep
  have lowAll := (chartTable ..).mp (repairedTables _ _ rep)
  have lowRows := lowAll Set.univ identity_chart.1 unitRow identity_chart
  rwa [recover_rows] at lowRows

private theorem row_sum (f : J → Bits M) (x : Bits J) :
    rowMap f x = ∑ j, x j • f j := by
  funext i
  rw [Finset.sum_apply]
  rfl

theorem rimCoordinates : RimCoordinates := by
  intro J _ n f
  refine ⟨(cyclicTranspose n).1,(cyclicReading n).2.1,?_⟩
  have eq : rowMap (derivative n ∘ f) = (derivative n).comp (rowMap f) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,row_sum,row_sum,map_sum]
    simp only [Function.comp_apply,map_smul]
  rw [rim,table,dual_dual,eq]

/-- The two branches of the converse give a common budget for either
the changes of the rows or a laminar approximation to the rows. -/
theorem rimCost : RimCost := by
  intro e
  obtain ⟨k,bound⟩ := Laminar.converse e
  refine ⟨k,?_⟩
  intro J _ n f near
  obtain ⟨vertex,gap⟩ := bound _ _ _ _ _ (rimCoordinates f)
  rcases near with h|h
  · left
    have lowRows := vertex h Set.univ identity_chart.1 unitRow identity_chart
    change editRows (derivative n ∘ (rowMap f ∘ unitRow)) Set.univ k at lowRows
    rwa [recover_rows] at lowRows
  right
  have tree := gap h Set.univ identity_chart.1 unitRow identity_chart
  rwa [recover_rows] at tree

end GroupOptimization.GeneralDeltaIP.Exterior

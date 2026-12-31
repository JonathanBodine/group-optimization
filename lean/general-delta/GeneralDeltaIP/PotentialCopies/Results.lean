import GeneralDeltaIP.DivideSpace.Results
import GeneralDeltaIP.DivideSpace.Core
import GeneralDeltaIP.CopyStep.Results
import GeneralDeltaIP.WireOrientation.Results
import GeneralDeltaIP.Subdivide.Results

/-!
# Signed replication of arbitrary potential coordinates

Duplicating a regular column changes only the regular core. For all
other positions the two new measurements form a path with one new
free potential. The distance to ground may grow after duplication.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

theorem potentialDuplicate : PotentialDuplicate := by
  intro q N h T fit i
  obtain ⟨A,V,t,D,B,rep,gr,pack⟩ := wired_of_any fit
  by_cases mem : i ∈ B
  · exact (DivideSpace.echo_wired rep gr pack mem).any
  have bound := subdivisionPacking D.graph _ _ (divideGraph D i) q pack
  exact Wired.any (A := 2*A+1) ⟨V ⊕ Bool,inferInstance,_,_,divideSpace D T B rep i mem,
    divideGround D i gr,bound⟩

theorem potentialCopies : PotentialCopies := by
  intro q
  refine copyStep _ ?_ ?_ (potentialDuplicate q)
  · intro N h T fit σ hs
    obtain ⟨A,hA⟩ := fit
    exact ⟨A,potentialSign q A T hA σ hs⟩
  intro N h T fit e
  obtain ⟨A,hA⟩ := fit
  exact ⟨A,potentialRename q A T hA e⟩

end GroupOptimization.GeneralDeltaIP.Gain

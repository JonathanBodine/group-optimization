import GeneralDeltaChallenges.SquareTestRank
import GeneralDeltaIP.SquareTestRoute.Results
import GeneralDeltaIP.LaminarCollapse.Results

/-! # From incompatible ordered configurations to the perimeter alternative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

theorem perimeterRouteOf (rank : EditGrid) (cost : EditCost) : PerimeterRoute := by
  intro conflict k
  choose b h len rule using conflict
  obtain ⟨r,_,fit⟩ := Laminar.exclusion (fun i ↦ h (k+2*i)) (fun i ↦ len _)
  let t := ∑ i ∈ Finset.range (r+1), (b (k+2*i)+i)
  refine ⟨max t r,?_⟩
  intro J _ n P small
  by_cases ok : changesAt (n := 4*n+3) P (max t r)
  · exact Or.inl ok
  right
  have avoid : Laminar.avoids P (fun i ↦ h (k+2*i)) r := by
    intro i hi Q edit found
    have a := rule _ Q (rank P Q (faces _ small) edit) found
    have u := cost P Q (derivative (4*n+3)) _ i edit a
    have bound : b (k+2*i)+i ≤ t := by
      apply single_le_sum (f := fun i ↦ b (k+2*i)+i) (fun _ _ ↦ Nat.zero_le _)
      exact mem_range.mpr (by omega)
    obtain ⟨V,dim,near⟩ := u
    exact ok ⟨V,dim.trans (bound.trans (le_max_left _ _)),near⟩
  obtain ⟨g,lam,le⟩ := fit P avoid
  exact ⟨g,lam,le.trans (le_max_right _ _)⟩

end GroupOptimization.GeneralDeltaIP.SquareTest

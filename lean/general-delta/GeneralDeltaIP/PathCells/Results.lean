import GeneralDeltaChallenges.PathOptions
import GeneralDeltaIP.PathBlocks.Results

/-! # A single row index for each nonempty block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem cells : Cells := by
  intro r n k p D P
  obtain ⟨self,same,nonempty,_,_,_⟩ := partition D P
  have dis (i j) (ne : i ≠ j) : Disjoint (cell D P i) (cell D P j) := by
    refine disjoint_left.mpr fun a hi hj ↦ ?_
    unfold cell at hi hj
    split at hi
    · rename_i mi
      split at hj
      · rename_i mj
        have eq := ((same i a).mp hi).trans ((same j a).mp hj).symm
        exact ne (le_antisymm (mi _ ((same i j).mpr eq)) (mj _ ((same j i).mpr eq.symm)))
      simp at hj
    simp at hi
  have onto (A) (h : A ∈ blocks D P) : ∃ i, cell D P i = A := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    let i := (block D P j).min' (nonempty _ h)
    have eq : block D P i = block D P j :=
      ((same _ _).mp (min'_mem _ _)).symm
    refine ⟨i,?_⟩
    rw [cell,eq,ite_eq_left (fun _ ha ↦ min'_le _ _ ha)]
  have covered (i) : ∃ j, i ∈ cell D P j := by
    obtain ⟨j,hj⟩ := onto _ (mem_image_of_mem (block D P) (mem_univ i))
    exact ⟨j,by rw [hj]; exact self i⟩
  refine ⟨?_,dis,eq_univ_of_forall (fun i ↦ ?_),onto,?_⟩
  · intro i
    unfold cell
    split
    · exact Or.inr (mem_image_of_mem _ (mem_univ i))
    exact Or.inl rfl
  · obtain ⟨j,hj⟩ := covered i
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  intro z
  funext i
  obtain ⟨j,hj⟩ := covered i
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (mem_univ _)]
  · simp [keep,hj]
  intro a _ ne
  simp [keep,disjoint_left.mp (dis j a ne.symm) hj]

end GroupOptimization.GeneralDeltaIP.PathPlacement

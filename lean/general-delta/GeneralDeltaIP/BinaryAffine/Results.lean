import GeneralDeltaChallenges.BinaryAffine
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.ForestParentCode.Results

/-! # Reading a binary affine solution from the dual table -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Matrix Finset GroupSFM GroupSFM.Machine

theorem affine : Affine := by
  rintro r n A ⟨v,hv⟩
  have kernel (x : Fin (n+1) → ZMod 2) : x ∈ space (checks A) ↔ A *ᵥ x = 0 := by
    rw [dual A,mem_dual_space]
  obtain ⟨c,eq⟩ := (mem_space_iff _ _).mp ((kernel _).mpr hv)
  have one : c ⬝ᵥ (checks A).col 0 = 1 := congrFun eq 0
  have hit : (nz ((checks A).col 0)).Nonempty := by
    by_contra h
    have zero : (checks A).col 0 = 0 := by
      funext j
      exact not_not.mp fun ne ↦ h ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    rw [zero,dotProduct_zero] at one
    exact zero_ne_one one
  have mem : pick A ∈ nz ((checks A).col 0) := by
    rw [pick,ForestCode.prefer,dite_eq_left hit]
    exact min'_mem _ hit
  have first : checks A (pick A) 0 = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (mem_filter.mp mem).2
  have row : Fin.cons 1 (solution A) = (checks A).row (pick A) := by
    funext j
    cases j using Fin.cases with
    | zero => exact first.symm
    | succ j => rfl
  rw [row,← kernel]
  exact Submodule.subset_span ⟨pick A,rfl⟩

theorem affineCode : AffineCode := by
  intro Ω E r n A size data
  have count := size.add (Run.one E)
  have table := dualCode count data
  have first : SP E (fun i ↦ vector ((checks (A i)).col 0)) :=
    (transposeCode table count).get (i := fun _ ↦ 0) (Run.zero E)
  have chosen : SP E (fun i ↦ .idx (pick (A i)).val) :=
    ForestCode.preferCode (x := fun _ ↦ 0) (Run.zero E) (supportCode first)
  have row := table.get (i := fun i ↦ pick (A i)) chosen
  refine size.vec fun D l j ↦ ?_
  exact (row.pull l).get (i := fun i ↦ i.2.succ) (j.add (Run.one D))

end GroupOptimization.GeneralDeltaIP.BinaryCode

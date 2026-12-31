import GeneralDeltaChallenges.GridConnect
import GeneralDeltaIP.GridMaximum.Results
import GeneralDeltaIP.GridCapacity.Basic

/-! # Extending a restriction by just its rank increase -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

omit [Fintype E] in
theorem rank_univ (U : Space E) : rk U Set.univ = finrank (ZMod 2) U := by
  have inj : Injective (restrictCoords (ZMod 2) (Set.univ : Set E)) :=
    fun _ _ h ↦ funext fun i ↦ congrFun h ⟨i,Set.mem_univ _⟩
  exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm

theorem rank_gain (U : Space E) (C : Set E) (sub : S ⊆ T) :
    rk U (T ∪ C) + rk U S ≤ rk U (S ∪ C) + rk U T := by
  have h : rk U (S ∪ C ∪ T) + rk U ((S ∪ C) ∩ T) ≤ rk U (S ∪ C) + rk U T :=
    finrank_project_submodular U _ _
  rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub] at h
  exact (Nat.add_le_add le_rfl (Linking.mono U (Set.subset_inter Set.subset_union_left sub))).trans h

theorem rank_extend (U : Space E) (S T : Set E) :
    ∃ C ⊆ T, Disjoint S C ∧ rk U (S ∪ C) = rk U (S ∪ T) ∧
      rk U (S ∪ C) = rk U S + C.ncard := by
  obtain ⟨C,sub,eq,add⟩ := Maximum.basis U S (T \ S)
  have union : S ∪ (T \ S) = S ∪ T := by ext; simp
  rw [union] at eq
  exact ⟨C,sub.trans Set.sdiff_subset,Set.disjoint_left.mpr fun _ h j ↦ (sub j).2 h,eq,add⟩

end GroupOptimization.GeneralDeltaIP.Grid

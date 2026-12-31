import GeneralDeltaIP.Binary.Projection

/-!
# Cut order via a single shore

The cut order is the codimension of the supported section in the
projection. Duality exchanges these two spaces and reverses the inclusion.
This proves the cut identities in facts a590f58fcafc01a3 and 9acefd678b034876.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι : Type} [Field K] (U V : Submodule K (ι → K)) (S : Set ι)

@[simp] theorem cutOrder_compl : cutOrder U Sᶜ = cutOrder U S := by
  rw [cutOrder, cutOrder, compl_compl, add_comm]

variable [Fintype ι]

theorem cutOrder_add_finrank_sectionSpace :
    cutOrder U S + finrank K (sectionSpace U S) = finrank K (project U S) := by
  have := finrank_sectionSpace_add_finrank_project U S
  have := Submodule.finrank_mono (sectionSpace_le_project U S)
  unfold cutOrder
  omega

theorem cutOrder_add_finrank :
    cutOrder U S + finrank K U = finrank K (project U S) + finrank K (project U Sᶜ) := by
  rw [← finrank_sectionSpace_add_finrank_project U S, ← add_assoc,
    cutOrder_add_finrank_sectionSpace]

theorem cutOrder_eq_distance : cutOrder U S = distance (sectionSpace U S) (project U S) := by
  classical
  rw [distance_of_le (sectionSpace_le_project U S),
    ← cutOrder_add_finrank_sectionSpace U S, Nat.add_sub_cancel]

theorem cutOrder_eq_zero_iff : cutOrder U S = 0 ↔ sectionSpace U S = project U S := by
  classical
  rw [cutOrder_eq_distance, distance_eq_zero_iff]

theorem cutOrder_le_finrank_project : cutOrder U S ≤ finrank K (project U S) :=
  (cutOrder_add_finrank_sectionSpace U S).symm ▸ Nat.le_add_right _ _

theorem cutOrder_le_finrank : cutOrder U S ≤ finrank K U :=
  (cutOrder_le_finrank_project U S).trans (finrank_project_le U S)

/-- Dimension of a dual projection. Using addition avoids truncated subtraction
when the original rank exceeds the number of surviving coordinates. -/
theorem finrank_project_dual_add_finrank [Fintype S] :
    finrank K (project (dual U) S) + finrank K U =
      Fintype.card S + finrank K (project U Sᶜ) := by
  rw [← dual_sectionSpace, ← finrank_sectionSpace_add_finrank_project U S, ← add_assoc,
    add_comm (finrank K (dual _)), finrank_add_finrank_dual]

@[simp] theorem cutOrder_dual : cutOrder (dual U) S = cutOrder U S := by
  classical
  rw [cutOrder_eq_distance, cutOrder_eq_distance, ← dual_project, ← dual_sectionSpace,
    distance_dual, distance_comm]

theorem cutOrder_le_finrank_dual : cutOrder U S ≤ finrank K (dual U) := by
  rw [← cutOrder_dual U]
  exact cutOrder_le_finrank (dual U) S

theorem cutOrder_le_card [Fintype S] : cutOrder U S ≤ Fintype.card S := by
  apply (cutOrder_le_finrank_project U S).trans
  simpa only [finrank_pi] using (project U S).finrank_le

/-- Changing the space by distance `r` increases each cut order by at most `2r`.
Swap the two spaces for the reverse inequality. -/
theorem cutOrder_le_add_two_mul_distance :
    cutOrder U S ≤ cutOrder V S + 2 * distance U V := by
  classical
  rw [cutOrder_eq_distance, cutOrder_eq_distance]
  have := distance_triangle (sectionSpace U S) (sectionSpace V S) (project U S)
  have := distance_triangle (sectionSpace V S) (project V S) (project U S)
  have := distance_sectionSpace_le U V S
  have hp := distance_project_le V U S
  rw [distance_comm V U] at hp
  omega

end GroupOptimization.GeneralDeltaIP.Binary

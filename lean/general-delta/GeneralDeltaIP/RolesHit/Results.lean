import GeneralDeltaChallenges.RolesOrder
import GeneralDeltaIP.RolesLines.Results
import GeneralDeltaIP.RolesSmall.Results

/-! # The local test for a cross jump -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem hit : Hit := by
  intro X h k A P obs i j
  have jump (u v) : hits P u v ↔ (outer P).jump u v = 1 :=
    (by decide : ∀ a b : ZMod 2, a ≠ b ↔ a + b = 1) _ _
  refine ⟨jump _ _,?_⟩
  rintro ⟨d,e⟩
  have eq := (smallChange obs i _ e).1 j
  have right := (shifted obs).1 j d 0
  have left := (lines obs).2 j d 0
  rw [shift_zero,← jump,hits,← eq.1,← eq.2.1] at right
  rw [shift_zero] at left
  have base := eq.2.2 false
  have both := eq.2.2 true
  simp only [reading,Bool.false_eq_true,ite_false,ite_true] at base both
  rw [base] at both
  rw [← add_left_cancel both] at left
  exact right.trans left.symm

end GroupOptimization.GeneralDeltaIP.Roles

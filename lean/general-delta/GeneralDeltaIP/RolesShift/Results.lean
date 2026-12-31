import GeneralDeltaChallenges.RolesLines
import GeneralDeltaIP.CrossConsistent.All
import GeneralDeltaIP.CrossPattern.Results
import GeneralDeltaIP.CrossLine.Results
import GeneralDeltaIP.AlignmentSubstitute.Results

/-! # The spatial line and the line of cross jumps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k}

@[simp] theorem shift_zero (i : Role A) : shift i 0 = i := by
  have e : (fun x ↦ i.idx x + 0) = i.idx := funext fun _ ↦ add_zero _
  exact (Role.mk.injEq _ _ _ _ _ _).mpr e

theorem shift_add (i : Role A) (a b : ℤ) : shift (shift i a) b = shift i (a+b) := by
  exact (Role.mk.injEq _ _ _ _ _ _).mpr (funext fun _ ↦ add_assoc _ _ _)

theorem sampled {P : Model A} (obs : observes A P) :
    admissible (outer P) ∧ ordered P := by
  have c : consistent P := observationConsistency obs
  exact ⟨outerAdmissible P c,order P c⟩

theorem shiftedOf (ls : Lines) : Shifted := by
  intro X h k A P obs
  have good (i : Role A) : line (outer P) (shift i) (shift i) :=
    induced P (sampled obs).2 _ _ ((ls obs).2 i)
  refine ⟨good,fun i ↦ ⟨_,_,good i,0,shift_zero _⟩,?_⟩
  intro i
  exact ⟨_,_,reverseLine _ _ _ (good i),-1,by simp⟩

end GroupOptimization.GeneralDeltaIP.Roles

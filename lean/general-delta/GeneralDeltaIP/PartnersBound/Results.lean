import GeneralDeltaIP.PartnersComplete.Results
import GeneralDeltaIP.PartnersStay.Results
import GeneralDeltaIP.PartnersRepeat.Results
import GeneralDeltaIP.PartnersManyBreaks.Results
import GeneralDeltaIP.PartnersManyDifferences.Results
import GeneralDeltaIP.PartnersMark.Results

/-! # No persistent error can occur in arbitrarily large numbers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem manyBreaks : ManyBreaks := manyBreaksOf marked

theorem manyDifferences : ManyDifferences := manyDifferencesOf marked

theorem repair : Repair := repairOf completion

theorem commonBounds : CommonBounds := by
  intro h k M f good
  have one : ∃ d, ∀ F, (breaks (M F)).ncard ≤ d := by
    by_contra! big
    obtain ⟨X,A,i,b,bad⟩ := manyBreaks M big
    obtain ⟨_,no,yes⟩ := (bad.and (stays M f good A i b)).exists
    exact no yes
  have two : ∃ d, ∀ F, (differences F.data (M F)).ncard ≤ d := by
    by_contra! big
    obtain ⟨X,A,i,b,c,bad⟩ := manyDifferences M big
    obtain ⟨_,no,yes⟩ := (bad.and (repeats M f good A i b c)).exists
    exact no yes
  obtain ⟨a,u⟩ := one
  obtain ⟨b,v⟩ := two
  exact ⟨max a b,fun F ↦ ⟨(u F).trans (le_max_left _ _),(v F).trans (le_max_right _ _)⟩⟩

end GroupOptimization.GeneralDeltaIP.Partners

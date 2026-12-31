import GeneralDeltaChallenges.AlignmentTwins
import GeneralDeltaIP.AlignmentSingleton.Results
import GeneralDeltaIP.AlignmentSubstitute.Results
import GeneralDeltaIP.TimedData.Results

/-! # Local tests on the two polarities and singleton exclusion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Alignment

open Finset Function Filter
open scoped Classical

open Relations Border Timed GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem localTests : LocalTests := by
  intro contact single R C S T _ _ A good
  have rev : admissible (reversed A) := Timed.reverse A good
  have left := contact A good
  have right := contact (reversed A) rev
  exact ⟨left,right,single A good left right,single (reversed A) rev right left⟩

theorem noSingleton : NoSingleton := noSingletonOf substitute

end GroupOptimization.GeneralDeltaIP.Alignment

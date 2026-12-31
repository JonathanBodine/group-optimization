import GeneralDeltaIP.RolesLines.Basic
import GeneralDeltaIP.RolesShift.Results
import GeneralDeltaIP.RolesExtend.Results
import GeneralDeltaIP.CrossExtract.Results

/-! # Sampling the interiors of arbitrarily long paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem obtainModel : Obtain := by
  intro X h k A
  exact Cross.extract A.G (fun x ↦ extend (A.world x)) Role.idx Role.idx
    (Eventually.of_forall fun x ↦ (extended (A.world x)).1)
    (A.common.mono fun _ e ↦ congrArg extend e) (distant A)

theorem lines : Lines := linesOf extended

theorem shifted : Shifted := shiftedOf lines

end GroupOptimization.GeneralDeltaIP.Roles

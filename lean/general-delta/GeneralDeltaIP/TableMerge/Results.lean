import GeneralDeltaIP.TableMerge.Basic
import GeneralDeltaIP.TableCorrections.Results

/-! # One edit for every partial column constraint -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem merge : Merge := merge_of_corrections corrections

end GroupOptimization.GeneralDeltaIP.TableEdit

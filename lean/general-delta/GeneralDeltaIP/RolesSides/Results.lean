import GeneralDeltaIP.RolesCancel.Results
import GeneralDeltaIP.RolesAdjacent.Results
import GeneralDeltaIP.RolesSideOrder.Results
import GeneralDeltaIP.RolesReadings.Results

/-! # Consecutive aligned lines preserve adjacency and cancel paired differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

theorem adjacent : Adjacent := adjacentOf sideOrder

theorem cancel : Cancel := cancelOf sideOrder directions readings

end GroupOptimization.GeneralDeltaIP.Roles

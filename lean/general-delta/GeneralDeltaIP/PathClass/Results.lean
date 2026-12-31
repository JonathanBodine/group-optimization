import GeneralDeltaIP.PathClassFinish.Results
import GeneralDeltaIP.PathClassBatch.Results
import GeneralDeltaIP.PathShiftReduce.Results

/-! # From a placement algorithm to graphic recovery -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

open TrimodularIP.Margin Certificates

theorem reduction : Reduction := by
  intro t solve
  have arg : Binary (@Query.src t) Query.src := Act.arg _ rfl
  exact finish (runAll (F := Query.F) (R := Query.R) t solve arg Query.bound)

theorem budget : Budget := fun solve ↦ PathShift.budget fun b ↦
  reduction (RecoverGraph.z b) (solve _ _)

end GroupOptimization.GeneralDeltaIP.PathClass

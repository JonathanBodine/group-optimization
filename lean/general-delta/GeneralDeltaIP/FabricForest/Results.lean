import GeneralDeltaIP.FabricTied.Results
import GeneralDeltaIP.FabricModel.Results
import GeneralDeltaIP.FabricProject.Results
import GeneralDeltaIP.FabricIndependent.Results
import GeneralDeltaIP.FabricExtend.Results

/-! # Retaining every virtual column while joining the tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

theorem projectDual : ProjectDual := projectDualOf tiedDual

theorem modelWords : ModelWords := modelWordsOf projectDual

theorem extend : Extend := extendOf triangle

theorem forest : Forest := by
  intro n b k S valid J
  induction J using Finset.induction_on with
  | empty =>
    have eq : lanes S false ∅ = allBags S false := by
      ext w
      simp [mem_lanes,mem_bags]
    rw [eq]
    exact independent (localRegular valid false)
  | @insert j J fresh ih => exact extend j valid fresh ih

end GroupOptimization.GeneralDeltaIP.Fabric

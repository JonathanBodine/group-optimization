import GeneralDeltaIP.AstraDisk.ApexPlacement
import GeneralDeltaIP.AstraDisk.RoomStack
import GeneralDeltaIP.AstraDisk.Boundaries

/-! # Uniform bounds for embedded deep disks and contracted apex grids -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Block PairRepair Interpolation Exterior CyclicTest Paper.S3
open GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings WallGraph
open scoped Classical

theorem embeddedConfigurations : EmbeddedConfigurations := by
  intro k
  obtain ⟨n,b,hn,h⟩ := configurationBound k
  refine ⟨n,b,hn,?_⟩
  intro m le E _ W S small
  obtain ⟨disk,apex⟩ := h m le W S small
  exact ⟨fun d ↦ disk d.finite,fun g ↦ apex g.finite⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk

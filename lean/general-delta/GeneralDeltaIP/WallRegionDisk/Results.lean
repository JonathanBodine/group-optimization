import GeneralDeltaIP.WallRegionDisk.Core
import GeneralDeltaIP.WallRegionAlignment.Results

/-! # Connectivity of a full panel and of the central labels in a disk -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem disk : Disk := disk_of_alignment alignment

theorem universal : Universal := universal_of_alignment alignment

end GroupOptimization.GeneralDeltaIP.WallRegion

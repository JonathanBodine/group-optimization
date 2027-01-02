import GroupOptimization.DeltaModularIP.Shared.Packing.DeviceReduction
import GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide

/-! # Marked packing, small lifts and optimization with a rational comparison -/

namespace GroupOptimization.DeltaModularIP.Shared

namespace Gain

theorem centeredPacking : CenteredPacking := Packing.layoutReduction Packing.layoutPacking

theorem residueWidth : ResidueWidth := centeredReduction centeredPacking

theorem robustWidth : RobustWidth := widthReduction residueWidth

theorem interiorRecovery : InteriorRecovery := interiorViaWidth flatness robustWidth

theorem generalSplitting : GeneralSplitting := (liftInduction thinSupports interiorRecovery).1

theorem generalLift : GeneralLift := (liftInduction thinSupports interiorRecovery).2

end Gain

end GroupOptimization.DeltaModularIP.Shared

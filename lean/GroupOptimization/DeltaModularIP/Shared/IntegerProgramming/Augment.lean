import GroupOptimization.DeltaModularIP.Shared.Packing.Localization

/-! # Positive circuit packing and the two-gain algorithm -/

namespace GroupOptimization.DeltaModularIP.Shared

namespace Packing

theorem bagDisplays : BagDisplays :=
  portReduction portConstruction graphPorts orderPorts matrixPorts

theorem regionDisplays : RegionDisplays := bagReduction bagDisplays

end Packing

namespace Gain

theorem positivePacking : PositivePacking := Packing.positiveReduction Packing.regionDisplays

theorem thinSupports : ThinSupports := thinViaPacking positivePacking

end Gain

end GroupOptimization.DeltaModularIP.Shared

/-! # Integral and binary splitting on any disjoint family of TU sections -/

set_option autoImplicit false


/-! # Exact binary recovery from a single marker

For the augmented chart the marker reads the first coefficient. Forgetting
it gives all the projected rows and loses no parameter. Setting it to zero
leaves precisely the private rows.
-/

set_option autoImplicit false


/-! # A balanced join from a large clique

For the comparison with the dual space it suffices to use a single
cut. Both shores are large because they contain many marked positions.
-/


import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.PortSign Shared.PortMinor
open private Shared.PortSign.DetectionProof.propagate from GroupOptimization.DeltaModularIP.Shared.PortSign.PortRigidity

variable {m : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X 2) (Z : Side)

def threeResidualDirections_aux_cols (H : Host m) (X : Finset (Fin H.h)) (Z : Side) :=
  (overQ H.C).submatrix id (Subtype.val : ↥(Z.labels X) → Fin H.h)

end
end GroupOptimization.DeltaModularIP
end

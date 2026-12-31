import GeneralDeltaIP.TransportAnnulus.Basic
import GeneralDeltaIP.TransportFaces.Results
import GeneralDeltaIP.TransportSphere.Results

/-! # Either boundary repair survives the annular extension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem annularTransfer : AnnularTransfer := annularTransfer_of_sphere sphereDual rimGraph faceGraph

end GroupOptimization.GeneralDeltaIP.Transport

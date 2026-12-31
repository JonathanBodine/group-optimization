import GeneralDeltaIP.CarveRestrict.Basic
import GeneralDeltaIP.CarveHide.Results
import GeneralDeltaIP.CarveForget.Results
import GeneralDeltaIP.CarveRelabel.Results

/-! # Preserving the disk on a different label type -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem relabel : Relabel := relabel_of_forget forget

theorem restrict : Restrict := restrict_of relabel hide

end GroupOptimization.GeneralDeltaIP.Carve

import GeneralDeltaIP.CarveCut.Results
import GeneralDeltaIP.CarveExtend.Results
import GeneralDeltaIP.CarveLocal.Results

/-! # The two disks and the intervening annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem localFaces : Local := local_of_part part

theorem cut : Cut := cut_of_laws part extend localFaces

end GroupOptimization.GeneralDeltaIP.Carve

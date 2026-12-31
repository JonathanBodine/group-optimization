import GeneralDeltaIP.SectorsSplit.Basic
import GeneralDeltaIP.SectorsDraw.Results
import GeneralDeltaIP.SectorsGlue.Results
import GeneralDeltaIP.SectorsTrim.Results

/-! # The cyclic order of the four contacts separates the two connected sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem draw : Draw := draw_of label glue

theorem separate : Split := split_of same

end GroupOptimization.GeneralDeltaIP.Sectors

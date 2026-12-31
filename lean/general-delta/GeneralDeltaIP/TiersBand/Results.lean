import GeneralDeltaChallenges.TiersEdge
import GeneralDeltaIP.CarveFinish.Results
import GeneralDeltaIP.SurfaceDelete.Results
import GeneralDeltaIP.SurfaceIdentify.Results

/-! # Retaining specified separating sets in a smaller annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

theorem band : Band := by
  intro E V F _ _ m n a b H p c d q y e t A wit pg L C sub cert
  have outer := (cut wit pg.row pg.col pg.sep).2.2
  obtain ⟨g,hg⟩ := Surface.representatives c d (side c d H t 0 \ L)
  refine ⟨F,inferInstance,_,_,_,_,Surface.delete outer sub hg,?_⟩
  intro B hb
  obtain ⟨seam,inL⟩ := cert B hb
  exact Surface.seamDelete sub hg seam (Set.inter_subset_left.trans inL)

end GroupOptimization.GeneralDeltaIP.Tiers

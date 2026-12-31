import GeneralDeltaChallenges.RoomsPaired
import GeneralDeltaIP.RoomsRaw.Basic
import GeneralDeltaIP.RoomsCells.Results
import GeneralDeltaIP.RoomsExpand.Results
import GeneralDeltaIP.RoomsFour.Results

/-! # The paired array in the original graph and its torso -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery

variable {E V I J : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B Z : Set V} {P : ℕ → ℕ → Set V} {W : Drawing a b H h}

theorem rawLayout : Raw := raw_of cells expand

theorem prepare_of (proj : Project) (tile : Double) (enter : Entry) : Prepare := by
  intro E V _ G o h W p Z data core k high
  obtain ⟨base,sub,corner,off⟩ := rawLayout W data.large data.parity
  have old := tile base k (by omega)
  have inside := sub.trans data.inside
  have bound (i j) (hi : i ≤ k) (hj : j ≤ k) :
      double (raw W) i j ⊆ area (raw W) (h-1) := by
    rintro w ⟨x,y,_,hx,_,hy,hw⟩
    exact ⟨x,y,by omega,by omega,by omega,by omega,hw⟩
  have small : area (double (raw W)) k ⊆ {o}ᶜ := by
    rintro w ⟨i,j,_,hi,_,hj,hw⟩
    exact inside (bound i j hi hj hw)
  refine ⟨old,small,?_,proj old _ _ small ?_⟩
  · rw [data.rim]
    refine Set.disjoint_left.mpr fun w hw hmem ↦ ?_
    rcases hmem with eq | rim'
    · exact small hw eq
    obtain ⟨i,j,_,hi,_,hj,x,y,hx,hx',hy,hy',hxy⟩ := hw
    exact Set.disjoint_left.mp (off x y (by omega) (by omega) (by omega) (by omega)) hxy rim'
  intro i j hi hj
  exact enter core.small inside ((bound i j hi hj).trans inside) (old.tied i j hi hj) core.corners
    (four base p (fun i ↦ corner i _ (data.corners i)) (2*i+1) (2*j+1) (by omega) (by omega))

end GroupOptimization.GeneralDeltaIP.Rooms

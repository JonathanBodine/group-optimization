import GeneralDeltaChallenges.WallGraphZone
import GeneralDeltaIP.WallGraphJoint.Results
import GeneralDeltaIP.WallGraphCrossing.Results
import GeneralDeltaIP.WallGraphRobust.Results

/-! # A surviving band rules out peripheral edges in one region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

theorem crossing : Crossing := crossing_of_robust robust

theorem bypass_of_miss (away : Miss) (safe : Avoid) : Bypass := by
  intro M V _ _ a b J n w R D A P small zone dis
  have connect {X : Set M} (tied : Together (graph a b) X X) :
      Linked a b X ∅ := robust a b X tied _ (by simp)
  have pairs (i j) (ne : i ≠ j) :
      (vertices a b (R.belt i) ∩ vertices a b (R.belt j)).Subsingleton :=
    joint a b _ _ (connect (R.linked i)) (connect (R.linked j)) (R.paired i j ne)
  obtain ⟨i,one⟩ := survives n (fun i ↦ vertices a b (R.belt i)) D small pairs
  have joined := robust a b _ (R.linked i) _ one
  have shared := joint a b _ _ (connect R.joins) (connect (R.linked i)) (R.apart i)
  obtain ⟨k,out⟩ := away a b _ _ D A P zone dis joined shared
  exact ⟨k,safe a b _ _ _ _ _ _ R.live R.whole (zone k) (R.split i) out⟩

end GroupOptimization.GeneralDeltaIP.WallGraph

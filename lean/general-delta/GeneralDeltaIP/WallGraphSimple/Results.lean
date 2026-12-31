import GeneralDeltaChallenges.WallGraphEdges
import GeneralDeltaIP.WallSelection.Results
import GeneralDeltaIP.BrickUnique.Results
import GeneralDeltaIP.TrackWall.Results

/-! # A subcubic inclusion with no loops or repeated edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

theorem simpleWall : SimpleWall := by
  intro s
  have thin := Wall.degree s
  have ne (i) : lo s i ≠ hi s i := fun eq ↦ thin.1 i (congrArg Subtype.val eq)
  refine ⟨⟨ne,?_⟩,ne,?_⟩
  · intro i j eq
    rcases eq with ⟨lo',hi'⟩|⟨left,right⟩
    · exact Brick.unique s i j lo' hi'
    have one := (Tracks.wallSteps s _ _).mp ⟨i,rfl,rfl⟩
    have two := (Tracks.wallSteps s _ _).mp ⟨j,rfl,rfl⟩
    rw [left,right] at one
    omega
  intro v
  apply le_trans _ (thin.2 v.val)
  refine Set.ncard_le_ncard ?_
  rintro e (h|h)
  · exact Or.inl (congrArg Subtype.val h)
  exact Or.inr (congrArg Subtype.val h)

end GroupOptimization.GeneralDeltaIP.WallGraph

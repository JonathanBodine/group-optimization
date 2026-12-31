import GeneralDeltaChallenges.SurfaceDisk
import GeneralDeltaIP.SurfaceAtlas.Results
import GeneralDeltaIP.AngularFinish.Results

/-! # Using the transferred boundary and the separating cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

theorem transfer : Transfer := by
  rintro E V _ _ m n a b H p y C ⟨F,_,c,d,q,r,data,_⟩
  exact ⟨F,inferInstance,Terrace.sub c H,Terrace.sub d H,Sum.elim q r,
    ((atlasTest a b H p y c d q r).mp data).sphere⟩

theorem disk : Surface.Disk := by
  rintro E V _ _ m n a b H p y C ⟨F,_,c,d,q,r,data,seams⟩ t k R nest support paths room
  have chart := (atlasTest a b H p y c d q r).mp data
  refine Angular.disk chart R nest ?_ paths room
  intro i
  obtain ⟨S,mem,sub⟩ := support i
  obtain ⟨f,first,last,quiet⟩ := seams S mem
  refine ⟨f,first,last,?_⟩
  intro e he
  have hit : e.val ∈ S := by
    by_contra miss
    apply he
    change f (c e.val) + f (d e.val) = 0
    rw [quiet _ e.property miss,CharTwo.add_self_eq_zero]
  exact ⟨sub (.inl ⟨e.val,⟨hit,e.property⟩,rfl⟩),sub (.inr ⟨e.val,⟨hit,e.property⟩,rfl⟩)⟩

end GroupOptimization.GeneralDeltaIP.Surface

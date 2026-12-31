import GeneralDeltaChallenges.SurfaceDelete
import GeneralDeltaIP.SceneryCollapse.Results

/-! # Reusing graph contractions on both sides of the annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

private def plain (a b : E → V) : Scenery.Scene E V where
  a := a
  b := b
  graph := Set.univ
  rim := ∅
  extra := 0
  hidden := ⊥
  quiet := fun _ _ _ ↦ rfl
  privateZero := by
    intro z hz
    rw [show z = 0 by simpa using hz]
    exact fun _ _ ↦ rfl
  outside := fun _ _ _ ↦ rfl

theorem representatives : Representatives := by
  intro E V a b P
  obtain ⟨g,h⟩ := Scenery.collapseExists (plain a b) P
  exact ⟨g,h.constant,h.preserve⟩

theorem factors : Factors := by
  intro E V a b P g h I f eq
  have collapse : Scenery.Collapse (plain a b) P g := ⟨h.pin,h.preserve⟩
  exact (Scenery.collapseFix collapse).1 f eq

end GroupOptimization.GeneralDeltaIP.Surface

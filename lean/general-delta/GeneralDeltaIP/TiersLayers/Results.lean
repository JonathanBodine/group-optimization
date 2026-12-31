import GeneralDeltaChallenges.TiersLayers
import GeneralDeltaIP.TiersCaps.Results
import GeneralDeltaIP.TiersGrade.Results
import GeneralDeltaIP.TiersIntermediate.Results

/-! # Supplying every annulus and separator of the disk test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

theorem caps : Caps := caps_of before intermediate

theorem layers : Layers := by
  intro E V F _ _ m l a b H p c d q R A f n y e t wit inj stack height eq pg j hj hi
  obtain ⟨sp,rest⟩ := divide pg
  rw [eq] at sp
  have all := intermediate stack height sp
  refine ⟨⟨?_,inj,fun i ↦ height.start _ (Set.mem_range_self _),?_,?_,?_,?_⟩,?_⟩
  · exact fun i h ↦ grade stack height i h.1
  · intro i
    have hi' : y i ∈ Rings.ring f (l+1) := by
      rw [height.equal _ (by omega) le_rfl,← eq]
      exact Set.mem_range_self _
    change f (y i) = _ at hi'
    omega
  · exact band wit pg (le_of_eq rest) (by simp)
  · exact fun i hj' hi' ↦ (all i (by omega) hi').2.1
  · exact fun i hj' hi' ↦ caps wit stack height sp j i hj hj' hi'
  exact fun i pos lt ↦ ⟨(all i pos (by omega)).1,(all i pos (by omega)).2.1⟩

end GroupOptimization.GeneralDeltaIP.Tiers

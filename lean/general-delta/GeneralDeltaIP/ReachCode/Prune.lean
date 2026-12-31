import GeneralDeltaChallenges.ReachCode
import GeneralDeltaIP.WalkUnit.Ends

/-! # One scan eliminates all dispensable arcs -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W)

private theorem decreasing : Antitone (prune L D s t) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [prune]
  dsimp only
  split
  · split
    · exact erase_subset _ _
    exact le_rfl
  exact le_rfl

private theorem retained (path : CanReach D s t) (k : ℕ) :
    CanReach (prune L D s t k) s t := by
  induction k with
  | zero => exact path
  | succ k ih =>
    rw [prune]
    dsimp only
    split
    · split
      · assumption
      exact ih
    exact ih

theorem thinRoute : ThinRoute := by
  intro W L D s t path
  unfold route
  refine ⟨decreasing L D s t (Nat.zero_le _), retained L D s t path _, ?_⟩
  intro e mem avoid
  obtain ⟨i, rfl⟩ := (L.prod L).e.surjective e
  have next := decreasing L D s t i.isLt mem
  have early : CanReach ((prune L D s t i.val).erase ((L.prod L).e i)) s t := by
    apply avoid.mono
    intro a ha
    obtain ⟨ne, ma⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨ne, decreasing L D s t i.isLt.le ma⟩
  change (L.prod L).e i ∈ prune L D s t (i.val + 1) at next
  rw [prune] at next
  simp [i.isLt, early] at next

end GroupOptimization.GeneralDeltaIP.Stable

import GeneralDeltaIP.DirectedFeedback.Induction
import GeneralDeltaIP.WallRings.Results
import GroupOptimization.Elementary.Unrooted

/-! # A bounded feedback vertex set from a directed packing limit

Keep only the arcs within the specified region. A large bramble would
force a subdivided wall with too many disjoint live rings. Thus a single
bramble threshold works throughout the clearing induction.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Packing BrambleWall

theorem directedFeedback : DirectedFeedback := by
  classical
  intro a
  obtain ⟨h, _, _, wall⟩ := Elementary.unrooted.{0}
  obtain ⟨b, bound⟩ := Feedback.bounded (Elementary.tower h (a+2)) a
  refine ⟨b, ?_⟩
  intro V _ D R lim
  let E : Digraph V := ⟨fun x y ↦ x ∈ R ∧ y ∈ R ∧ D.Adj x y⟩
  have live (S : Finset V) : Live E S ↔ S ⊆ R ∧ Live D S := by
    constructor
    · intro hs
      refine ⟨?_, hs.1, ?_⟩
      · intro x hx
        obtain ⟨_, _, e⟩ := hs.2 x hx
        exact e.1
      intro x hx
      obtain ⟨y, hy, e⟩ := hs.2 x hx
      exact ⟨y, hy, e.2.2⟩
    rintro ⟨sub, hs, step⟩
    refine ⟨hs, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, e⟩ := step x hx
    exact ⟨y, hy, sub hx, sub hy, e⟩
  have avoid : ∀ B, SimpleIsIntersectingBramble E B →
      ¬ SimpleHittingNumberGe B (Elementary.tower h (a+2)) := by
    intro B bramble hit
    obtain ⟨W⟩ := wall (a+2) (by omega) V E B bramble hit
    obtain ⟨g, hg, disj⟩ := wallRings (by omega) W
    have := lim _ g (fun i ↦ (live _).mp (hg i)) disj
    omega
  have small : Limit (fun S ↦ S ⊆ R ∧ Live E S) a :=
    fun n f hf ↦ lim n f fun i ↦ (live _).mp (hf i).2
  obtain ⟨X, hx, hits⟩ := bound E avoid R small
  exact ⟨X, hx, fun S hs ls ↦ hits S hs ((live S).mpr ⟨hs, ls⟩)⟩

end GroupOptimization.GeneralDeltaIP.Flow

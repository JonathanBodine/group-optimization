import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Wing.Boundary
import GroupOptimization.DeltaModularIP.Shared.Wing.Merge

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Lemma B.10 (Blocks). Partition into small blocks of order at most ν with
private bases. A simplification with more than three elements is three-connected
for ν = 1 and internally four-connected for ν = 2. In the latter case each
nonsingleton has order two and representatives for all three directions,
inside the block itself if it is bad. -/
theorem blocks [Fintype E] (V : BinarySpace E) (ν : ℕ) (small : Set E → Prop)
    (hν : ν = 1 ∨ ν = 2) (hs : Designation V ν small)
    (hc : ν = 2 → ThreeConnected V) :
    ∃ (p : E → E) (J : Set E),
      (∀ c, conn V (block p c) ≤ ν ∧ small (block p c)) ∧ PrivateBases V p J ∧
      (∀ R, Simplification (cleared V J) R → 3 < Nat.card R →
        (ν = 1 → ThreeConnected (proj (cleared V J) R)) ∧
        (ν = 2 → InternallyFourConnected (proj (cleared V J) R))) ∧
      (ν = 2 → ∀ c, let D := block p c
        2 ≤ Nat.card D → conn V D = 2 ∧ Representatives (cleared V J) D Set.univ ∧
          (¬ GoodTwo V D → Representatives (cleared V J) D D)) := by
  rcases hν with rfl | rfl
  · obtain ⟨p, J, hp, hb, h⟩ := Block.orderOne V small (asTangle hs)
    refine ⟨p, J, fun c ↦ ⟨?_, (hp c).2⟩, hb, ?_, fun h₂ ↦ by contradiction⟩
    · rw [conn_eq]
      exact (hp c).1
    intro R hR hsize
    exact ⟨fun _ ↦ (three_iff _).mpr (h R (asSimplification hR) hsize),
      fun h₂ ↦ by contradiction⟩
  have h3 := (three_iff _).mp (hc rfl)
  obtain ⟨p, J, sys, h⟩ := Shared.Wing.orderTwo V small h3 (asTangle hs)
  refine ⟨p, J, fun c ↦ ⟨?_, (sys.parts c).2⟩, sys.pins, ?_, ?_⟩
  · rw [conn_eq]
    exact (sys.parts c).1
  · intro R hR hsize
    have hi := h R (asSimplification hR) hsize
    refine ⟨fun h₁ ↦ by contradiction, fun _ ↦ ⟨(three_iff _).mpr
      ⟨hi.1, fun S ↦ (hi.2 S).1⟩, ?_⟩⟩
    intro S
    rw [conn_eq]
    have low := (hi.2 S).2
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at low
    exact low
  intro _ c D hD
  obtain ⟨active, shown, _⟩ := sys.wings c hD
  refine ⟨(conn_eq V D).trans active.2.1, shown, fun bad ↦ ?_⟩
  exact Shared.Wing.suppliers V small p J h3 sys c
    ⟨active.2.1, fun hgood ↦ bad (good_of_augments hgood)⟩

end GroupOptimization.DeltaModularIP.Reduction
end

import GeneralDeltaChallenges.CrossLinks

namespace GroupOptimization.GeneralDeltaIP.Cross

open Timed

private theorem columnTime (a : ℤ) (bit : Bool) : ∃ b, decide (b ≤ a) = bit := by
  cases bit
  · exact ⟨a+1, decide_eq_false (by omega)⟩
  · exact ⟨a, decide_eq_true le_rfl⟩

private theorem rowTime (b : ℤ) (bit : Bool) : ∃ a, decide (b ≤ a) = bit := by
  cases bit
  · exact ⟨b-1, decide_eq_false (by omega)⟩
  · exact ⟨b, decide_eq_true le_rfl⟩

theorem linksOf (rd : Read) : Links := by
  intro R C S T P ord i j
  obtain ⟨choices, switch⟩ := rd P ord i j
  constructor
  · intro spatial
    obtain ⟨ne, rule⟩ := switch spatial
    constructor
    · apply Relation.ReflTransGen.single
      intro a
      obtain ⟨b, time⟩ := columnTime a (firstBit P i j)
      refine ⟨b, ?_⟩
      rw [arc, time, rule, ite_eq_left rfl]
      exact ne
    · apply Relation.ReflTransGen.single
      intro b
      obtain ⟨a, time⟩ := rowTime b (!firstBit P i j)
      refine ⟨a, ?_⟩
      rw [arc, time, rule, ite_eq_right (by simp)]
      exact Ne.symm ne
  · intro flat ne
    have zero : P.inner.jump i j = 0 :=
      ((show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _).resolve_right flat
    have fixed (b : Bool) : reading P.inner i j b = P.inner.base i j := by
      simp [reading, zero]
    rcases choices false with up | down
    · rw [fixed] at up
      refine .inl ⟨up, _, _, .refl, ?_, .refl⟩
      intro a b
      rw [arc, fixed, up]
      exact ne
    · rw [fixed] at down
      refine .inr ⟨down, _, _, .refl, ?_, .refl⟩
      intro b a
      rw [arc, fixed, down]
      exact Ne.symm ne

end GroupOptimization.GeneralDeltaIP.Cross

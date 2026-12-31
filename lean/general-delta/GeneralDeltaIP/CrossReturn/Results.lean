import GeneralDeltaChallenges.CrossWalk

namespace GroupOptimization.GeneralDeltaIP.Cross

private theorem stamp {R C S T : Type} {P : Pattern R C S T} {i j : Vertex R C}
    (h : walk P i j) :
    ∃ t : ℤ, Relation.ReflTransGen (timedArc P) (i, 0) (j, t) := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ next ih =>
    obtain ⟨s, prev⟩ := ih
    obtain ⟨t, edge⟩ := next s
    exact ⟨t, .tail prev edge⟩

private theorem closeWalk {V : Type} {E : V → V → Prop} {x y z : V}
    (path : Relation.ReflTransGen E x y) (last : E y z) : Relation.TransGen E x z := by
  induction path generalizing z with
  | refl => exact .single last
  | tail _ edge ih => exact .tail (ih edge) last

theorem noReturnOf (nc : NoTimedCycle) : NoReturn := by
  intro R C S T P ord i j fixed back
  obtain ⟨t, path⟩ := stamp back
  exact nc P ord (j, 0) (closeWalk path (fixed t 0))

theorem beforeOf (nr : NoReturn) : Before := by
  intro R C S T P ord
  have travel (i j) (h : before P i j) : walk P i j := by
    obtain ⟨a, b, left, edge, right⟩ := h
    exact (left.tail (show step P a b from fun t ↦ ⟨0, edge t 0⟩)).trans right
  have prepend (i j k) (h : walk P i j) (cmp : before P j k) : before P i k := by
    obtain ⟨a, b, left, edge, right⟩ := cmp
    exact ⟨a, b, h.trans left, edge, right⟩
  refine ⟨?_, travel, prepend, ?_, fun i j k h ↦ prepend i j k (travel i j h)⟩
  · rintro i ⟨a, b, left, edge, right⟩
    exact nr P ord a b edge (right.trans left)
  · rintro i j k ⟨a, b, left, edge, right⟩ h
    exact ⟨a, b, left, edge, right.trans h⟩

end GroupOptimization.GeneralDeltaIP.Cross

import GeneralDeltaChallenges.RolesSides
import GeneralDeltaIP.RolesOrder.Results

/-! # Reading an incidence from the side prescribed by the order -/

namespace GroupOptimization.GeneralDeltaIP.Roles

open Timed GroupOptimization.GeneralDeltaIP.Cross

theorem readings : Readings := by
  intro X h k A P obs i c
  have ord : ordered P := (sampled obs).2
  have diag (j : Role A) : spatial P j j :=
    ((lines obs).1 j j).mpr (.inl (equivalences.1.refl j))
  obtain ⟨choices, rule⟩ := Cross.read P ord i c
  refine ⟨?_, ?_, ?_⟩
  · intro off a b
    have eq : P.upper i c = P.lower i c := not_ne_iff.mp off
    rcases choices a with left | right
    · simp [seen, left, eq]
    · simp [seen, right, eq]
  · intro live b
    have same := (orientation P ord).1 i i c (diag i) live
    rw [(rule live).2]
    cases b <;> simp [face, first, seen, same]
  · intro _ b dir a
    obtain ⟨irrefl, _, pre, post, _⟩ := beforeLaws P ord
    have endLink := (links P ord c c).1 (diag c)
    -- A reading from the opposite side would allow a step closing a strict cycle.
    by_contra diff
    cases b
    · have back : step P (.inr c) (.inl i) := by
        intro t
        obtain ⟨s, phase⟩ : ∃ s, decide (t ≤ s) = a := by
          cases a
          · exact ⟨t-1, decide_eq_false (by omega)⟩
          · exact ⟨t, decide_eq_true le_rfl⟩
        refine ⟨s, ?_⟩
        rw [arc, phase]
        exact diff
      exact irrefl _ (post _ _ _ dir (endLink.1.tail back))
    · have back : step P (.inl i) (.inr c) := by
        intro t
        obtain ⟨s, phase⟩ : ∃ s, decide (s ≤ t) = a := by
          cases a
          · exact ⟨t+1, decide_eq_false (by omega)⟩
          · exact ⟨t, decide_eq_true le_rfl⟩
        refine ⟨s, ?_⟩
        rw [arc, phase]
        exact diff
      exact irrefl _ (pre _ _ _ (endLink.2.head back) dir)

end GroupOptimization.GeneralDeltaIP.Roles

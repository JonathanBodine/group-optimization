import GeneralDeltaChallenges.ConsoleProgram
import GeneralDeltaIP.ConsoleAction.Results

/-! # A single reading sets a row and copies a neighbouring site -/

namespace GroupOptimization.GeneralDeltaIP.Console

open Signal Border Finset

theorem valueChange : ValueChange := by
  intro R C S T _ _ P o x z a b c
  have cancel : ∀ u v w : ZMod 2, u + v + (u + w) = v + w := by decide
  have offset : ∀ u v w t : ZMod 2, (u + t)*w + (v + t)*w = (u + v)*w := by decide
  unfold value
  rw [cancel]
  simp only [evaluate, Pi.add_apply, ← sum_add_distrib, offset]

theorem setOneWorks : SetOne := by
  intro R C S T _ _ P o r c hit
  have spec : specifies P o {r} {c} (setOne P o r c) := by
    intro x z a b
    simp only [Set.mem_singleton_iff, forall_eq]
    have law (fixed : ∀ i, i ≠ r → b i = a i) :
        value P o x z b c = 0 ↔ b r = a r + value P o x z a c := by
      have eq := valueChange P o x z a b c
      unfold evaluate at eq
      rw [sum_eq_single r, hit, mul_one, Pi.add_apply] at eq
      · exact (by decide : ∀ u v w t : ZMod 2,
          u + v = w + t → (v = 0 ↔ t = w + u)) _ _ _ _ eq
      · intro i _ ne
        simp [fixed i ne, show ∀ u : ZMod 2, u + u = 0 by decide]
      · simp
    constructor
    · rintro ⟨fixed, zero⟩
      funext i
      by_cases eq : i = r
      · simpa [setOne, eq] using (law fixed).mp zero
      · simpa [setOne, eq] using fixed i eq
    · rintro rfl
      have fixed : ∀ i, i ≠ r → setOne P o r c x z a i = a i := by
        intro i ne
        simp [setOne, ne]
      exact ⟨fixed, (law fixed).mpr (by simp [setOne])⟩
  exact ⟨spec, simultaneous P o _ _ _ (Set.finite_singleton _) spec⟩

theorem program : Program := by
  intro R C S T _ _ P o r c hit
  obtain ⟨spec, act⟩ := setOneWorks P o r c hit
  refine ⟨_, act, ?_⟩
  intro x z a
  obtain ⟨fixed, zero⟩ := (spec x z a _).mpr rfl
  exact ⟨fixed, zero c rfl⟩

theorem copy : Console.Copy := by
  intro n E C S T _ _ P o link i j adj
  have ne : j ≠ i := by omega
  have data : ∃ c, P.jump (.inl i) c = 1 ∧
      ∀ x z a, extras a = 0 → value P o x z a c = 0 → sites a i = sites a j := by
    rcases adj with ij | ji
    · obtain ⟨c, hit, _, eq⟩ := link i j ij
      exact ⟨c, hit, fun x z a h ↦ (eq x z a h).mp⟩
    · obtain ⟨c, _, hit, eq⟩ := link j i ji
      exact ⟨c, hit, fun x z a h zero ↦ ((eq x z a h).mp zero).symm⟩
  obtain ⟨c, hit, eq⟩ := data
  obtain ⟨f, act, spec⟩ := program P o (.inl i) c hit
  refine ⟨f, act, ?_⟩
  intro x z a
  obtain ⟨fixed, zero⟩ := spec x z a
  have ext : extras (f x z a) = extras a := funext fun e ↦ fixed (.inr e) (by simp)
  refine ⟨ext, ?_⟩
  intro start
  have same (l : Fin n) (h : l ≠ i) : sites (f x z a) l = sites a l :=
    fixed (.inl l) (by simp [h])
  funext l
  by_cases equal : l = i
  · simpa [overwrite, equal] using (eq x z _ (ext.trans start) zero).trans (same j ne)
  · simpa [overwrite, equal] using same l equal

end GroupOptimization.GeneralDeltaIP.Console

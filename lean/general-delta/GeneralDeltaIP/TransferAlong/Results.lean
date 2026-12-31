import GeneralDeltaChallenges.TransferRelay
import GeneralDeltaIP.ConsoleKit.Results

/-! # Relaying a value along consecutive links -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Console

theorem alongOfLinks : Along := by
  intro n C S T _ P o h links i j
  have dist : ∃ d : ℕ, i.val + d = j.val ∨ j.val + d = i.val :=
    ⟨j.val - i.val + (i.val - j.val), by omega⟩
  obtain ⟨d, gap⟩ := dist
  induction d generalizing i with
  | zero =>
    have eq : i = j := Fin.ext (by omega)
    subst j
    refine ⟨fun _ _ a ↦ a, Signal.identity P o, fun _ _ _ ↦ ⟨rfl, rfl, ?_, fun _ _ ↦ rfl⟩⟩
    simp [CharTwo.add_self_eq_zero]
  | succ d ih =>
    have step : ∃ k : Fin n, (i.val+1 = k.val ∨ k.val+1 = i.val) ∧
        (k.val + d = j.val ∨ j.val + d = k.val) := by
      rcases gap with gap | gap
      · exact ⟨⟨i.val+1, by omega⟩, .inl rfl, .inl (by dsimp; omega)⟩
      · exact ⟨⟨i.val-1, by omega⟩, .inr (by dsimp; omega), .inr (by dsimp; omega)⟩
    obtain ⟨k, adj, closer⟩ := step
    apply Console.weaken (Console.seq (links i k adj) (ih k closer))
    rintro _ _ a b ⟨c, ⟨ac, source, first, off⟩, cb, _, last, rest⟩
    refine ⟨cb.trans ac, ?_, ?_, ?_⟩
    · exact (rest i (by unfold betweenSites; omega)).trans source
    · rw [last, first, ac, add_assoc, ← add_mul, add_assoc (h i), ← add_assoc (h k),
        CharTwo.add_self_eq_zero, zero_add]
    · intro t outside
      unfold betweenSites at outside
      exact (rest t (by unfold betweenSites; omega)).trans (off t (by unfold betweenSites; omega))

end GroupOptimization.GeneralDeltaIP.Transfer

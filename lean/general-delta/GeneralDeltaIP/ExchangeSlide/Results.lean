import GeneralDeltaChallenges.ExchangeMoves
import GeneralDeltaIP.ConsoleKit.Results
import GeneralDeltaIP.ConsoleRoad.Results
import GeneralDeltaIP.WiringCopies.Results

/-! # Comparing two cleared readings and sliding a site value -/

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Finset Console Border
open scoped Classical

theorem reread : Reread := by
  intro R C S T _ _ P o x z a b c i j ne left right first second fixed
  have eq := valueChange P o x z a b c
  rw [first, second, zero_add, evaluate, ← sum_subset (subset_univ ({i,j} : Finset R))] at eq
  · simp [ne, left, right] at eq
    exact (by decide : ∀ u v : ZMod 2, 0 = u + v → u = v) _ _ eq
  · intro r _ outside
    simp only [mem_insert, mem_singleton, not_or] at outside
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (P.jump r c) with zero | one
    · rw [zero, mul_zero]
    · rw [Pi.add_apply, fixed r one outside.1 outside.2, CharTwo.add_self_eq_zero, zero_mul]

theorem slide : Slide := by
  intro n C S T _ P q path i j le
  obtain ⟨U, moves, _⟩ := makeKit P (start P q) (roadLinks P q path)
  obtain ⟨f, run, hit, off⟩ := Wiring.copies U i j
  rw [moves] at run
  apply weaken run
  intro x z a b spec
  have eq := spec.2 (show extras a = 0 from funext fun e ↦ Empty.elim e)
  rw [eq]
  refine ⟨congrArg (sites a) hit, ?_⟩
  intro t away
  apply congrArg (sites a)
  apply off
  rw [min_eq_left le, max_eq_right le]
  omega

end GroupOptimization.GeneralDeltaIP.Exchange

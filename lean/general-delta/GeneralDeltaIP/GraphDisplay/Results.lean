import GeneralDeltaChallenges.Displays
import GeneralDeltaIP.Heavy.Results

/-!
# Packing from a graph display

The load at any one graph vertex is bounded by the load at its tag.
The tags may repeat, since the directed packing theorem checks the
capacity separately at each vertex.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

theorem graphDisplayBound (k : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      GraphDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) B := by
  obtain ⟨b, _, bound⟩ := directedPacking k
  refine ⟨b * 2 * (k + 1), ?_⟩
  intro n P display ι _ g w good pos _ load
  obtain ⟨a, D, tag, lim, show_live⟩ := display
  choose f live active using fun i ↦ show_live _ (good i)
  let L := 2 * ((k : ℝ) + 1)
  have hL : 0 < L := by unfold L; positivity
  have cap : Load f (fun i ↦ w i / L) 1 := by
    intro v
    have h : (∑ i, if v ∈ f i then w i else 0) ≤ L := by
      refine (sum_le_sum fun i _ ↦ ?_).trans (load (tag v))
      by_cases hi : v ∈ f i
      · simp [hi, active i v hi]
      simp only [ite_eq_right hi]
      split
      · exact le_rfl
      · exact pos i
    simpa only [sum_div, ite_div, zero_div] using (div_le_one hL).mpr h
  have total := bound D lim f (fun i ↦ w i / L) live (fun i ↦ div_nonneg (pos i) hL.le) cap
  rw [← sum_div, div_le_iff₀ hL] at total
  simpa [L, mul_assoc] using total

end GroupOptimization.GeneralDeltaIP.Packing

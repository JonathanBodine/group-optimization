import GeneralDeltaChallenges.LiftBox
import Mathlib.Tactic.Linarith

/-! # Moving a free coordinate to the boundary of a unit box -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

/-- Coordinates strictly between the two bounds. -/
def free {N : ℕ} (x : Fin N → ℝ) : Finset (Fin N) :=
  univ.filter fun i ↦ 0 < x i ∧ x i < 1

@[simp] theorem mem_free {N : ℕ} {x : Fin N → ℝ} {i : Fin N} :
    i ∈ free x ↔ 0 < x i ∧ x i < 1 := by
  simp [free]

namespace BoxVertex

/-- For a moving coordinate, time to the endpoint in its direction. -/
private def limit (x w : ℝ) : ℝ := if 0 < w then (1 - x) / w else -x / w

private theorem hit {x w : ℝ} (hx : 0 < x ∧ x < 1) (hw : w ≠ 0) :
    0 < limit x w ∧ (x + limit x w * w = 0 ∨ x + limit x w * w = 1) := by
  unfold limit
  split
  · exact ⟨div_pos (sub_pos.mpr hx.2) ‹0 < w›, .inr (by rw [div_mul_cancel₀ _ hw]; linarith)⟩
  · have hn : w < 0 := lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < w›) hw
    exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos hx.1) hn,
      .inl (by rw [div_mul_cancel₀ _ hw, add_neg_cancel])⟩

private theorem before {x w t : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hw : w ≠ 0)
    (ht : 0 < t) (hb : t ≤ limit x w) : 0 ≤ x + t * w ∧ x + t * w ≤ 1 := by
  unfold limit at hb
  split at hb
  · rename_i hp
    exact ⟨add_nonneg hx.1 (mul_pos ht hp).le, by linarith [(le_div_iff₀ hp).mp hb]⟩
  · have hn : w < 0 := lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < w›) hw
    constructor
    · linarith [(le_div_iff_of_neg hn).mp hb]
    · exact (add_le_of_nonpos_right (mul_neg_of_pos_of_neg ht hn).le).trans hx.2

/-- Only moving coordinates enter the minimum. Every fixed coordinate
stays fixed, and at least one previously free coordinate reaches a bound. -/
theorem step {N : ℕ} {x w : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : On (free x) w) (hw : w ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ (x + t • w) i ∧ (x + t • w) i ≤ 1) ∧
      free (x + t • w) ⊂ free x := by
  let D := univ.filter fun i ↦ w i ≠ 0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  obtain ⟨i, hi, hm⟩ := D.exists_min_image (fun k ↦ limit (x k) (w k))
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hn := (mem_filter.mp hi).2
  have hf : i ∈ free x := by by_contra h; exact hn (hs i h)
  obtain ⟨ht, he⟩ := hit (mem_free.mp hf) hn
  refine ⟨_, ht, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : w k = 0
    · simpa [hk] using hx k
    exact before (hx k) hk ht (hm k (mem_filter.mpr ⟨mem_univ _, hk⟩))
  · intro k hk
    by_contra h
    exact h (by simpa [hs k h] using hk)
  · intro h
    have hb := mem_free.mp (h hf)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb
    rcases he with e | e <;> linarith

end BoxVertex
end GroupOptimization.GeneralDeltaIP.Gain

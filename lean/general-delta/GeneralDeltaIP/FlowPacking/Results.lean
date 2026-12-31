import GeneralDeltaIP.Heavy.Results
import GeneralDeltaIP.LiveFlow.Results
import GeneralDeltaIP.SupportPacking.Results

/-! # Packing for circulation kernels, with an arbitrary allowed support -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

variable {N h k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}

/-- Disjoint auxiliary sets give disjoint positive words if each
can be lifted using only labels from its own set. -/
theorem limit_of_lifts (lim : PackLimit T F k) {P : Finset (Fin N) → Prop}
    (lift : ∀ S, P S → ∃ x, PositiveWord T F x ∧ On S x) : Limit P k := by
  intro n f hf pair
  choose g word sub using fun i ↦ lift _ (hf i)
  refine lim n g word (fun i ↦ ?_)
  by_cases h : ∃ j, i ∈ f j
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rcases (word j).2.1 i with z|z <;> omega
    exact fun l _ ne ↦ sub l i (fun hi ↦ disjoint_left.mp (pair ne) hi hj)
  simp only [not_exists] at h
  rw [sum_eq_zero (fun j _ ↦ sub j i (h j))]
  exact zero_le_one

theorem flowPacking : FlowPacking := by
  intro k
  obtain ⟨b,hb,bound⟩ := directedPacking k
  refine ⟨b,hb,?_⟩
  intro V _ N h tail head T F flow lim ι _ f w words nn load
  have hl : Limit (Live (consecutive tail head F)) k :=
    limit_of_lifts lim (fun _ hl ↦ live_flow flow hl)
  exact bound _ hl _ w (fun i ↦ flow_live flow (words i)) nn (support_load words load)

end GroupOptimization.GeneralDeltaIP.Packing

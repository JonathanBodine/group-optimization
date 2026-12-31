import GeneralDeltaChallenges.Bias
import GeneralDeltaIP.MarkCount.Results

/-! # Averaging a common radius over all edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

theorem radiusBound (hg : 0 < g) (h : Loads G U μ) (f : ℕ → V → V → ℚ)
    (each : ∀ x ∈ U, ∀ y ∈ U, G.adj x y →
      (∑ i ∈ range g, f i x y) ≤ 32 * (length a x y : ℚ)) :
    ∃ t < g, (g : ℚ) * (∑ x, ∑ y, μ x y * f t x y) ≤ 32 * price μ a := by
  let p := fun i ↦ ∑ x, ∑ y, μ x y * f i x y
  have avg : (∑ i ∈ range g, p i) ≤ 32 * price μ a := by
    unfold p price
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro x _
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro y _
    by_cases hz : μ x y = 0
    · simp [hz]
    obtain ⟨hx,hy,e⟩ := h.supported x y hz
    rw [← mul_sum,mul_left_comm (32 : ℚ)]
    exact mul_le_mul_of_nonneg_left (each x hx y hy e) (h.nonneg x y)
  obtain ⟨i,hi,low⟩ := exists_min_image (range g) p ⟨0,mem_range.mpr hg⟩
  have le := sum_le_sum (s := range g) (f := fun _ ↦ p i) (g := p) low
  refine ⟨i,mem_range.mp hi,?_⟩
  simpa only [sum_const,card_range,nsmul_eq_mul] using le.trans avg

theorem cheapWave : CheapWave := by
  intro V _ G A a g R C sub few nn hg μ h
  let f := fun t x y ↦ if R.costs C x y t then (1 : ℚ) else 0
  have each (x) (hx : x ∈ A) (y) (hy : y ∈ A) (e : G.adj x y) :
      (∑ t ∈ range g, f t x y) ≤ 32 * (length a x y : ℚ) := by
    simp only [f,← sum_filter,sum_const, nsmul_eq_mul,mul_one]
    exact_mod_cast markCount R C sub few nn x hx y hy e
  simpa [f,toll,mul_ite] using radiusBound hg h f each

end GroupOptimization.GeneralDeltaIP.Stable

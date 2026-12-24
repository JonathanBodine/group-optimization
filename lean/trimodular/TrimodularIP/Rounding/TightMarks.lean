import TrimodularIP.Rounding.MultiplierStep

/-! # Positive multipliers belong to the zero-price face of Lemma 8.4 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Marked

open Circuits Sites Representatives Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {c : (ι → ℝ) →ₗ[ℝ] ℝ} {X : κ → ι} {a : κ → ℝ}

/-- A mark unused by all positive circuits can be given multiplier zero
without affecting any circuit price. Thus positive multipliers always
have tight witnesses, even before omitting identically zero positions. -/
theorem positive_forces_tight (hv : UnitSpace V) (ha : a ∈ Set.Icc 0 1)
    (hprice : Price V (adjusted X c a))
    (hmin : ∀ b : κ → ℝ, b ∈ Set.Icc 0 1 → Price V (adjusted X c b) → ∑ k, a k ≤ ∑ k, b k)
    (i : κ) (hi : 0 < a i) :
    ∃ q, Circuit V q ∧ 0 ≤ q ∧ q (X i) ≠ 0 ∧ adjusted X c a (realVec q) = 0 := by
  apply tight_of_positive hv ha hprice hmin i hi
  by_contra h
  let b := fun k ↦ if k = i then 0 else a k
  have hba : b ≤ a := fun k ↦ by
    by_cases hk : k = i
    · subst k
      simpa [b] using hi.le
    · simp [b, hk]
  have hb : b ∈ Set.Icc 0 1 := by
    refine ⟨fun k ↦ ?_, hba.trans ha.2⟩
    by_cases hk : k = i
    · simp [b, hk]
    · simpa [b, hk] using ha.1 k
  have hp : Price V (adjusted X c b) := by
    apply price_of_circuits hv
    intro q hq hn
    have hz : q (X i) = 0 := by_contra fun he ↦ h ⟨q, hq, hn, he⟩
    have he : adjusted X c b (realVec q) = adjusted X c a (realVec q) := by
      rw [adjusted_apply, adjusted_apply]
      apply congrArg (fun t ↦ c (realVec q) - t)
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = i
      · simp [hk, hz]
      · simp [b, hk]
    rw [he]
    exact hprice _ hq.elementary.mem (fun j ↦ by simpa using hn j)
  exact (hmin b hb hp).not_gt (sum_lt_sum (fun k _ ↦ hba k)
    ⟨i, mem_univ i, by simpa [b] using hi⟩)

end GroupOptimization.TrimodularIP.Marked

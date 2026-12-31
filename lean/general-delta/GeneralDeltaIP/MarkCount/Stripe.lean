import GeneralDeltaChallenges.Wave

/-! # Counting charged offsets at a single center

With nonnegative prices the charge is covered by the two stripes.
With opposite prices the negative stripe is nested inside the
nonnegative stripe. Only the two outer intervals contribute.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

private theorem interval_count (S : Finset ℕ) (g : ℕ) (lo hi : ℤ)
    (inside : ∀ t ∈ S, lo ≤ (g : ℤ) + t ∧ (g : ℤ) + t < hi) :
    S.card ≤ (hi - lo).toNat := by
  rw [← card_range (hi - lo).toNat]
  refine card_le_card_of_injOn (fun t ↦ ((g : ℤ) + t - lo).toNat) ?_ ?_
  · intro t ht
    have := inside t ht
    apply mem_range.mpr
    dsimp only
    omega
  intro t ht u hu eq
  have := inside t ht
  have := inside u hu
  dsimp only at eq
  omega

private theorem cover_count (S : Finset ℕ) (g : ℕ) (l r u v : ℤ)
    (cover : ∀ t ∈ S, (l ≤ (g : ℤ) + t ∧ (g : ℤ) + t < r) ∨
      (u ≤ (g : ℤ) + t ∧ (g : ℤ) + t < v)) :
    S.card ≤ (r - l).toNat + (v - u).toNat := by
  let first (t : ℕ) := l ≤ (g : ℤ) + t ∧ (g : ℤ) + t < r
  rw [← card_filter_add_card_filter_not (s := S) first]
  refine Nat.add_le_add (interval_count _ g l r fun _ ht ↦ (mem_filter.mp ht).2)
    (interval_count _ g u v ?_)
  intro t ht
  obtain ⟨mem, miss⟩ := mem_filter.mp ht
  exact (cover t mem).resolve_left miss

theorem stripeCount : StripeCount := by
  intro g d e p q nonneg left right
  by_cases hp : 0 ≤ p
  · by_cases hq : 0 ≤ q
    · apply le_trans (cover_count _ g (4*d - 4*p) (4*d + 4*p) (4*e - 4*q) (4*e + 4*q) ?_)
      · omega
      intro t ht
      have h := (mem_filter.mp ht).2
      simp only [charge, stripe, abs_of_nonneg hp, abs_of_nonneg hq] at h
      exact h.imp (fun m ↦ m.2.1) (fun m ↦ m.2.1)
    apply le_trans (cover_count _ g (4*d - 4*p) (4*e + 4*q) (4*e - 4*q) (4*d + 4*p) ?_)
    · omega
    intro t ht
    have h := (mem_filter.mp ht).2
    simp only [charge, stripe, abs_of_nonneg hp, abs_of_neg (not_le.mp hq)] at h
    omega
  have hq : 0 ≤ q := by omega
  apply le_trans (cover_count _ g (4*e - 4*q) (4*d + 4*p) (4*d - 4*p) (4*e + 4*q) ?_)
  · omega
  intro t ht
  have h := (mem_filter.mp ht).2
  simp only [charge, stripe, abs_of_neg (not_le.mp hp), abs_of_nonneg hq] at h
  omega

end GroupOptimization.GeneralDeltaIP.Stable

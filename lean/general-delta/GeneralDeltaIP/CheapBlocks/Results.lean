import GeneralDeltaChallenges.CheapBlocks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! # At least half the blocks cost at most twice the average -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

private theorem select_half {m k : ℕ} (h : Fin m → ℚ) {q : ℚ}
    (hk : 2*k ≤ m) (hq : 0 ≤ q) (hn : ∀ i, 0 ≤ h i) (sum : (∑ i, h i) ≤ q) :
    ∃ U : Finset (Fin m), U.card = k ∧ ∀ i ∈ U, m * h i ≤ 2*q := by
  let A := univ.filter fun i ↦ m * h i ≤ 2*q
  suffices k ≤ A.card by
    obtain ⟨U, sub, eq⟩ := exists_subset_card_eq this
    exact ⟨U, eq, fun i hi ↦ (mem_filter.mp (sub hi)).2⟩
  by_contra! few
  have card := card_add_card_compl A
  rw [Fintype.card_fin] at card
  have ne : Aᶜ.Nonempty := card_pos.mp (by omega)
  have large : (m : ℚ) ≤ 2 * (Aᶜ.card : ℚ) := by exact_mod_cast (by omega : m ≤ 2 * Aᶜ.card)
  have strict : (∑ _i ∈ Aᶜ, 2*q) < ∑ i ∈ Aᶜ, m * h i := by
    apply sum_lt_sum_of_nonempty ne
    intro i hi
    exact lt_of_not_ge fun le ↦ mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, le⟩)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at strict
  have sub : (∑ i ∈ Aᶜ, h i) ≤ q :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hn i)).trans sum
  linarith only [strict, mul_le_mul_of_nonneg_right large hq,
    mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg m)]

theorem cheapBlocks : CheapBlocks := by
  intro m d k b z h hk room hb hz hn total
  have two : 2*k ≤ m :=
    (Nat.mul_le_mul_right k (show 2 ≤ 2*tax d by unfold tax; omega)).trans room
  have pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have mb := mul_nonneg pos.le hb
  obtain ⟨U, card, cheap⟩ := select_half h two (add_nonneg mb hz) hn total
  have rate : (2:ℚ)*tax d*k ≤ m := by exact_mod_cast room
  have bound : (∑ i ∈ U, (tax d:ℚ)*(h i+b)) ≤ ((4*tax d*k:ℕ):ℚ)*b + z := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_sum]
    have one (i) (hi : i ∈ U) :
        (m:ℚ) * (tax d * (h i+b)) ≤ tax d * (4*m*b+2*z) := by
      have estimate : (m:ℚ)*(h i+b) ≤ 4*m*b+2*z := by linarith only [cheap i hi, mb]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg _)
    refine (sum_le_sum one).trans ?_
    rw [sum_const, nsmul_eq_mul, card]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right rate hz]
  refine ⟨U, card.ge, fun X hx ↦ ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hx fun i _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hn i) hb)).trans bound

end GroupOptimization.GeneralDeltaIP.PolyHit

import GeneralDeltaIP.RootCount.Positions

/-! # Bounding the deficit in the opposite root count

An entry of minus one at the positive position is either counted
directly or charged to a nonzero entry at the zero position or on B.
Conformality bounds the absolute mass at the zero position.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

variable {n m : ℕ} {f : Fin m → Fin n → ℤ} {π : Fin 3 → Fin n}
  {B : Finset (Fin n)} {t : Transfer} {p r : Fin 3}

private theorem charge (root : Root t) (hp : t p = 1) (hr : t r = 0)
    (i : Fin m) (tiny : Tiny (f i ∘ π))
    (bal : f i (π 0) + f i (π 1) + f i (π 2) = 0) :
    -f i (π p) ≤ |f i (π r)| + (∑ a ∈ B, |f i a|) +
      (if i ∈ opposite f π B t then 1 else 0) := by
  have lo : -1 ≤ f i (π p) := (abs_le.mp (tiny p)).1
  have nn := abs_nonneg (f i (π r))
  have pos : 0 ≤ ∑ a ∈ B, |f i a| := sum_nonneg fun _ _ ↦ abs_nonneg _
  split
  · omega
  rename_i miss
  by_cases neg : f i (π p) = -1
  · by_cases zero : f i (π r) = 0
    · have eq : f i ∘ π = -t := root.opposite_of_entries hp hr bal neg zero
      have bad : ¬ ∀ a ∈ B, f i a = 0 := fun h ↦ miss (mem_filter.mpr ⟨mem_univ _, eq, h⟩)
      push Not at bad
      obtain ⟨a, ha, nz⟩ := bad
      have le := single_le_sum (f := fun j ↦ |f i j|) (fun j _ ↦ abs_nonneg _) ha
      have := abs_pos.mpr nz
      omega
    have := abs_pos.mpr zero
    omega
  omega

theorem rootCount : RootCount := by
  intro n m f π B t C W root _ tiny bal conform close cap
  obtain ⟨p, r, hp, hr⟩ := root.positions
  have count : -(∑ i, f i (π p)) ≤ (∑ i, |f i (π r)|) +
      (∑ a ∈ B, ∑ i, |f i a|) + ((opposite f π B t).card : ℤ) := by
    have total := sum_le_sum (s := univ) fun i _ ↦
      charge (B := B) root hp hr i (tiny i) (bal i)
    rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib,
      sum_comm (s := univ) (t := B)] at total
    simpa [← sum_filter] using total
  have real : -((∑ i, f i (π p) : ℤ) : ℝ) ≤ ((∑ i, |f i (π r)| : ℤ) : ℝ) +
      (∑ a ∈ B, ((∑ i, |f i a| : ℤ) : ℝ)) + ((opposite f π B t).card : ℝ) := by
    exact_mod_cast count
  have bound : (∑ a ∈ B, ((∑ i, |f i a| : ℤ) : ℝ)) ≤ (B.card : ℝ) * C :=
    (sum_le_sum cap).trans_eq (by simp)
  have pos := (abs_le.mp (close p)).2
  rw [hp, Int.cast_one, mul_one] at pos
  have unused := close r
  rw [hr, Int.cast_zero, mul_zero, add_zero] at unused
  rw [conform, Int.cast_abs] at real
  linarith

end GroupOptimization.GeneralDeltaIP.Packing

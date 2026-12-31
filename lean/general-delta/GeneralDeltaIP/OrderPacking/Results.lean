import GeneralDeltaChallenges.HeightPacking

/-!
# Bounding total weight by the range of the weighted height

Every strictly increasing integral potential increases by at least one
on some comparable pair of extremes. All comparable pairs contribute
nonnegatively, so their total weighted increase bounds the packing.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

theorem heightPacking_of_range (range : HeightRange) : HeightPacking := by
  classical
  intro V E _ occ k L hL cuts extremes ι _ g w inc pos load
  obtain ⟨A, B, ha, hb, cover⟩ := extremes
  let P := (A ×ˢ B).filter (fun pair ↦ pair.1 ≤ pair.2)
  have size : (P.card : ℝ) ≤ (k : ℝ)^2 := by
    have bound : P.card ≤ k * k :=
      (card_filter_le ..).trans (by rw [card_product]; exact Nat.mul_le_mul ha hb)
    rw [sq]
    exact_mod_cast bound
  let H (x : V) := ∑ i, w i * (g i x : ℝ)
  have mono : Monotone H := by
    intro x y h
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by exact_mod_cast (inc i).1 h) (pos i)
  have diff (x y : V) : H y - H x = ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) := by
    simp only [H, mul_sub, sum_sub_distrib]
  have bound := range occ k L hL cuts H mono
    (fun e x hx y hy ↦ (diff x y).trans_le (load e x hx y hy))
  let contribution (i : ι) (p : V × V) := w i * ((g i p.2 : ℝ) - (g i p.1 : ℝ))
  have charge (i : ι) : w i ≤ ∑ p ∈ P, contribution i p := by
    obtain ⟨mon, x, y, xy, lt⟩ := inc i
    obtain ⟨a, memA, ax⟩ := (cover x).1
    obtain ⟨b, memB, yb⟩ := (cover y).2
    have mem : (a, b) ∈ P :=
      mem_filter.mpr ⟨mem_product.mpr ⟨memA, memB⟩, ax.trans (xy.trans yb)⟩
    have strict := (mon ax).trans_lt (lt.trans_le (mon yb))
    have gap : (1 : ℝ) ≤ (g i b : ℝ) - (g i a : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ g i b - g i a by omega)
    refine (le_mul_of_one_le_right (pos i) gap).trans ?_
    apply single_le_sum (f := contribution i) _ mem
    intro p hp
    exact mul_nonneg (pos i) (sub_nonneg.mpr (by exact_mod_cast mon (mem_filter.mp hp).2))
  calc
    _ ≤ ∑ i, ∑ p ∈ P, contribution i p := sum_le_sum fun i _ ↦ charge i
    _ = ∑ p ∈ P, (H p.2 - H p.1) := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ ↦ (diff p.1 p.2).symm
    _ ≤ ∑ _p ∈ P, ((k : ℝ) + 1) * (L + 1) := sum_le_sum fun p _ ↦ bound p.1 p.2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc ((k : ℝ)^2)]
      exact mul_le_mul_of_nonneg_right size (by positivity)

end GroupOptimization.GeneralDeltaIP.Packing

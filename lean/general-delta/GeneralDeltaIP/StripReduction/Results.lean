import GeneralDeltaIP.StripReduction.Pairs
import GeneralDeltaIP.RegionMass.Results

/-! # Bounding cut mass by short gaps

Cover the effective cuts by the pairs of pins they separate. Each
pair costs at most the short-gap distance bound because its two pins
were chosen in a single gap.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

theorem stripReduction : StripReduction := by
  classical
  intro interval restrict short q L
  obtain ⟨n, pins⟩ := interval q
  obtain ⟨k, B, pos, gaps⟩ := short q L
  obtain ⟨b, large⟩ := exists_nat_gt ((k*k*(n*n) : ℕ) * B)
  refine ⟨b, ?_⟩
  intro G V I _ _ _ _ _ card D test H _ S w mem eff nn loc
  obtain ⟨F, size, bar, near⟩ := gaps card D test S w mem nn loc
  have pick (X Y) (gap : CutSystem.Gap F X Y) :=
    let hx := bar.safe X gap.1
    let hy := bar.safe Y gap.2.1
    let safe := StripReduction.safe hx hy
    pins card D X Y hx.1 hy.1 gap.2.2.1 safe.1 safe.2
  obtain ⟨C, count, useful, hit⟩ := StripReduction.pairs restrict bar size pick
  refine (mass_of_cover nn C (fun p i ↦ ¬ (p.1 ∈ S i ↔ p.2 ∈ S i))
    (fun i ↦ hit _ (mem i) (eff i)) (B := B) ?_).trans ?_
  · intro p hp
    obtain ⟨X, Y, gap, x, y⟩ := useful p hp
    refine le_trans (le_of_eq ?_) (near X Y gap _ _ x y)
    rw [sum_filter]
    exact sum_congr rfl fun i _ ↦ by by_cases h : p.1 ∈ S i ↔ p.2 ∈ S i <;> simp [h]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) pos.le).trans large.le

end GroupOptimization.GeneralDeltaIP.Packing

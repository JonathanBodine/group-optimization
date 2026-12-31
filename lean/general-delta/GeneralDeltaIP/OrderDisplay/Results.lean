import GeneralDeltaChallenges.Displays
import GeneralDeltaIP.TensionPacking.Results

/-! # Packing through an ordered display

For each ordered pair in an occurrence, the tagged coordinate bounds
the potential difference. Its active weight therefore bounds the total
weighted increase on that pair, as required by height packing.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

/-- The mass bound depends only on the common cut and extremal bounds
and the load allowed on each tagged coordinate. -/
theorem orderDisplayBound (k : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      OrderDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) B := by
  let B := (k + 1)^2 * ((k + 1) + 1) * (2 * (k + 1) + 1)
  refine ⟨B, ?_⟩
  intro n P display ι _ f w words nn unit load
  obtain ⟨a, b, ord, occ, tag, cuts, ext, read⟩ := display
  choose g inc diff using fun i ↦ read (f i) (words i)
  have cap (e : Fin b) (x : Fin a) (hx : x ∈ occ e) (y : Fin a) (hy : y ∈ occ e) :
      ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) ≤ 2 * ((k : ℝ) + 1) := by
    refine le_trans (sum_le_sum fun i _ ↦ ?_) (load (tag e x y))
    have le := mul_le_mul_of_nonneg_left (diff i e x hx y hy) (nn i)
    by_cases zero : f i (tag e x y) = 0
    · simpa [zero] using le
    · simpa [zero, (unit i (tag e x y)).resolve_left zero] using le
  have total := @heightPacking (Fin a) (Fin b) ord occ (k + 1) (2 * ((k : ℝ) + 1))
    (by positivity) cuts ext ι _ g w inc nn cap
  simpa only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    using total

end GroupOptimization.GeneralDeltaIP.Packing

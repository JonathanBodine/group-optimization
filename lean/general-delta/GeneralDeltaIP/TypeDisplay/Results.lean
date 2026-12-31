import GeneralDeltaChallenges.Displays
import GeneralDeltaIP.RareTypes.Results
import GeneralDeltaIP.SupportMass.Results

/-!
# Fractional load of a display with at most 243 oriented types

Select one admissible support for each vector. Each displayed label
inherits the load bound of its tagged coordinate, even if several labels
share a tag. The rare types cover the supports with at most `243 * k` labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

theorem typeDisplayBound (k : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      TypeDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) B := by
  classical
  refine ⟨243 * k * (2 * (k + 1)), ?_⟩
  rintro n P ⟨a, τ, Q, tag, lim, replace, read⟩ ι _ g w hp nn _ cap
  obtain ⟨Z, _, small, hits⟩ := typeCover τ univ Q lim (fun _ _ ↦ subset_univ _)
    (fun S hs R _ ↦ replace S hs R)
  choose f valid charged using fun i ↦ read (g i) (hp i)
  have load : Load f w (2 * ((k : ℝ) + 1)) := by
    intro j
    refine le_trans (sum_le_sum ?_) (cap (tag j))
    intro i _
    by_cases h : j ∈ f i
    · simp [h, charged i j h]
    · rw [ite_eq_right h]
      exact ite_nonneg le_rfl (nn i)
  refine (load.hit nn Z (fun i ↦ hits _ (valid i))).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul 2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (by positivity)

end GroupOptimization.GeneralDeltaIP.Packing

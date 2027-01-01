import GeneralDeltaIP.Paper7.Price
import GeneralDeltaIP.Interpolation.Means

/-! # Theorem 7.1, priced box interpolation -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Gain Gain.Site

theorem priced : Priced := by
  intro N h r a B G _ _ T W γ hr ha hB split l u f t g c ι _ x w _ hx hp hw mean
  let m := a * B * (a * B).factorial
  let H := 2 * (r + 1)
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB)
    (Nat.factorial_pos _)
  have hH : 0 < H := by unfold H; omega
  choose v hv using fun i => (hx i).2.2.2
  have hs (i : ι) : Site T W γ m f t g ((H : ℤ) • v i) (x i) := by
    refine ⟨(hx i).2.1, (hx i).2.2.1, ?_⟩
    rw [hv, ← mul_smul, mul_comm (m : ℤ), ← Nat.cast_mul]
    rfl
  have hmean (j : Fin r) : ∑ i, w i * (v i j : ℝ) = 0 :=
    centered (v := fun i => v i j) (u := fun i => (W *ᵥ x i) j)
      (Nat.mul_pos hH hm) hw (mean j) fun i => congrFun (hv i) j
  let p := fun i => c ⬝ᵥ (fun j => (x i j : ℝ))
  obtain ⟨κ, _, k, b, hc, hb, hsum, he, he'⟩ := sparse v p w hp hw
  have hzero : Feasible H (v ∘ k) 0 (fun i => (H : ℝ) * b i) := by
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) (hb i), ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, mul_one]
    · intro j
      simp [mul_assoc, ← Finset.mul_sum, he, hmean]
  have hsites (i) : Site T W γ m f t g ((H : ℤ) • (v ∘ k) i) ((x ∘ k) i) := hs (k i)
  obtain ⟨y, ⟨hy, hg, ht⟩, hyb, hle⟩ := price_box (by unfold H; omega)
    (by unfold H; omega) (halves ha hB split) hsites (fun i => (hx (k i)).1)
    (fun _ h => reach ha split rfl hm hH hsites h.choose_spec) hzero c
  rw [smul_zero, add_zero] at ht
  refine ⟨y, hyb, hy, hg, ht, ?_⟩
  change c ⬝ᵥ _ ≤ ∑ i, w i * p i
  rw [← he']
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hH : (0 : ℝ) < H)
  rw [Finset.mul_sum]
  simp only [mul_assoc] at hle
  exact hle

end GroupOptimization.GeneralDeltaIP.Paper.S7

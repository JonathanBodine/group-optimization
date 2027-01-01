import GeneralDeltaChallenges.AstraPackingInterpolation
import GeneralDeltaIP.Paper7.Price
import GeneralDeltaIP.Interpolation.Means

/-! # Lemma 17.6. Price interpolation for arbitrary spacing -/

namespace GroupOptimization.GeneralDeltaIP.AstraPacking

open Matrix Gain Gain.Site Paper.S7

theorem price : Price := by
  intro N h r a B H G _ _ T W γ ha hM split l u f t g c ι _ x w _ hx hp hw mean
  by_cases easy : r = 0 ∨ B = 0
  · have one : Nonempty ι := by
      by_contra! he
      simp at hw
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
      (fun i ↦ c ⬝ᵥ (fun j ↦ (x i j : ℝ))) Finset.univ_nonempty
    refine ⟨x i,(hx i).1,(hx i).2.1,(hx i).2.2.1,?_,?_⟩
    · rcases easy with e|e
      · subst r;exact Subsingleton.elim ..
      obtain ⟨z,hz⟩ := (hx i).2.2.2
      simpa [e] using hz
    calc
      _ = ∑ j, w j * (c ⬝ᵥ fun k ↦ (x i k : ℝ)) := by rw [← Finset.sum_mul,hw,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hi j hj) (hp j)
  have hr : 0 < r := by omega
  have hB : 0 < B := by omega
  let m := a * B * (a * B).factorial
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB)
    (Nat.factorial_pos _)
  have hH : 0 < H := by omega
  choose v hv using fun i => (hx i).2.2.2
  have hs (i : ι) : Site T W γ m f t g ((H : ℤ) • v i) (x i) := by
    refine ⟨(hx i).2.1, (hx i).2.2.1, ?_⟩
    rw [hv, ← mul_smul, mul_comm (m : ℤ), ← Nat.cast_mul]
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
  obtain ⟨y, ⟨hy, hg, ht⟩, hyb, hle⟩ := price_box (by omega)
    (by omega) (halves ha hB split) hsites (fun i => (hx (k i)).1)
    (fun _ h => reach ha split rfl hm hH hsites h.choose_spec) hzero c
  rw [smul_zero, add_zero] at ht
  refine ⟨y, hyb, hy, hg, ht, ?_⟩
  change c ⬝ᵥ _ ≤ ∑ i, w i * p i
  rw [← he']
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hH : (0 : ℝ) < H)
  rw [Finset.mul_sum]
  simp only [mul_assoc] at hle
  exact hle

end GroupOptimization.GeneralDeltaIP.AstraPacking

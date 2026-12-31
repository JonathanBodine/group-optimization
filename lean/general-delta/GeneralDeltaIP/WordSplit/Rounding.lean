import GeneralDeltaChallenges.WordSplit

/-! # One proper cut from a small nonnegative lift

If the content n is large, scale the binary word by L/n. Its support
does not grow and its gain is a prescribed L-multiple. Small-lift
rounding immediately gives a nontrivial subword of that gain.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

theorem scaled_reading {n h : ℕ} (H : Matrix (Fin h) (Fin n) ℤ) (z : Fin n → ℤ) (s : ℝ) :
    H.map (Int.castRingHom ℝ) *ᵥ (s • (fun j ↦ (z j : ℝ))) =
      s • (fun i ↦ ((H *ᵥ z) i : ℝ)) := by
  rw [mulVec_smul]
  exact congrArg (s • ·) (funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec H z i).symm)

theorem WordRounding.cuts {a d : ℕ} (round : WordRounding a d) :
    ∃ B, 0 < B ∧ BinarySplitting a d B := by
  obtain ⟨ε,L,hε,hL,h⟩ := round
  obtain ⟨b,hb⟩ := exists_nat_gt ((L : ℝ) / ε)
  refine ⟨max L b,hL.trans_le (le_max_left ..),?_⟩
  intro N m r T W hr stack z p _ n hz ht _ hw hn
  have hl := lt_of_le_of_lt (le_max_left ..) hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hL.trans hl
  have hs : (L : ℝ) / n ≤ ε := by
    rw [div_le_iff₀ hp, mul_comm]
    have hn' : (b : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans_lt hn
    exact (div_lt_iff₀ hε).mp (hb.trans hn') |>.le
  let x := (L / (n : ℝ)) • fun j ↦ (z j : ℝ)
  have box (i) : 0 ≤ x i ∧ x i ≤ ε * (z i : ℝ) := by
    have hzi : (0 : ℝ) ≤ z i := by rcases hz i with he|he <;> simp [he]
    exact ⟨mul_nonneg (by positivity) hzi,mul_le_mul_of_nonneg_right hs hzi⟩
  refine (h T W hr stack z hz ht x p box ?_ ?_).imp fun v hv ↦
    ⟨L,hL,hl,hv⟩
  · unfold x
    rw [scaled_reading,ht]
    funext i
    simp
  · unfold x
    rw [scaled_reading,hw]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    field_simp

end GroupOptimization.GeneralDeltaIP.Gain

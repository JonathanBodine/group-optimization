import GeneralDeltaIP.PositiveCircuit.Results
import GeneralDeltaIP.SparseResidual.Minimum
import GeneralDeltaIP.ThinLift.Divide

/-! # A fractional cover excludes a small nonzero gain

Minimize cover cost towards an independent support. Any nonzero
coordinate left there is at least 1/d!, so a positive word on this
support would be covered by less than one.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem cover_bound {N b d : ℕ} {c x : Fin N → ℝ}
    (hc : ∀ i, 0 ≤ c i) (sum : (∑ i, c i) ≤ (b : ℝ))
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial)) :
    (d.factorial : ℝ) * ∑ i, c i * |x i| < 1 := by
  have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  let τ := 1 / (((b : ℝ) + 1) * d.factorial)
  calc
    _ ≤ (d.factorial : ℝ) * ∑ i, c i * τ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) hd.le
      rw [abs_of_nonneg (box i).1]
      exact mul_le_mul_of_nonneg_left (box i).2 (hc i)
    _ ≤ (d.factorial : ℝ) * (b * τ) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sum (by unfold τ; positivity)) hd.le
    _ = (b : ℝ) / (b + 1) := by unfold τ; field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)

theorem noSmallGain : NoSmallGain := by
  intro N h r b d T W s F cover x v hx box ht hw
  obtain ⟨c,hc,sum,hit⟩ := cover
  have stacked := stacked_reading (L := 1) (p := v) ht (by simpa using hw)
  obtain ⟨y,he,sign,price,den⟩ := absolute_preimage s.minors x c _ hc stacked
  obtain ⟨yt,yw⟩ := split_reading he
  have pos (i) := (sign i).1 (box i).1
  by_contra ne
  have nz : y ≠ 0 := by
    rintro rfl
    apply ne
    simpa [realGain,funext_iff] using yw.symm
  obtain ⟨u,bu,ut,un,sub⟩ := positive_subword s.tu s.full y pos nz yt
  have hu : On F u := by
    intro i hi
    exact sub i (le_antisymm ((sign i).2 (hx i hi).le) (pos i))
  have one := hit u ⟨hu,bu,ut,un⟩
  have cheap : c ⬝ᵥ realGain u ≤ (d.factorial : ℝ) * ∑ i, c i * |y i| := by
    rw [dotProduct,mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_left_comm,abs_of_nonneg (pos i)]
    apply mul_le_mul_of_nonneg_left _ (hc i)
    obtain ⟨t,eq⟩ := den i
    have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    rcases bu i with z|z
    · simp only [realGain,z,Int.cast_zero]
      exact mul_nonneg hd.le (pos i)
    have py : 0 < y i := (pos i).lt_of_ne (fun e ↦ by have := sub i e.symm; omega)
    have pt : 0 < t := by exact_mod_cast ((mul_pos hd py).trans_eq eq)
    rw [eq]
    simp only [realGain,z,Int.cast_one]
    exact_mod_cast (show 1 ≤ t by omega)
  exact (cover_bound hc sum box).not_ge (one.trans (cheap.trans
    (mul_le_mul_of_nonneg_left price (by positivity))))

end GroupOptimization.GeneralDeltaIP.Gain

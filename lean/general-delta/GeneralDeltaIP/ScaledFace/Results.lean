import GeneralDeltaIP.ScaledFace.Hull
import GeneralDeltaIP.FlatHits.Results
import GeneralDeltaIP.Flatness.Results

/-!
# Recovering the scaled target as a binary word

The joint pivot supplies the integral gain lattice required for
interpolation. With the corresponding modulus, the support bound
and one exchange place the target in the hull. Grid closure then
recovers a word with that gain and the specified support.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ}

theorem Frame.closedGrid (frame : Frame T W d) (split : Splits T W B)
    (hr : 0 < r) (hb : 0 < B) (hd : 0 < d) (F : Finset (Fin N)) :
    ClosedGrid T W F (modulus r 1 B d) := by
  obtain ⟨J, hj⟩ := frame.joint.pivot
  have full := fullGains_of_pivot T W J d hj (frame.joint.bound J)
  have solve := interpolation T W (0 : Fin N → Unit) B d hb hd hr split full
  rw [Fintype.card_unit] at solve
  exact ClosedGrid.of_interpolation solve F

theorem scaledRecovery : ScaledRecovery := by
  intro r d B C hr hd hb hc
  let Q := modulus r 1 B d
  have pos : 0 < Q :=
    Nat.mul_pos (by omega : 0 < 4 * (r+1)) (period_pos (by decide : 0 < 1) hb d)
  have dvd : B * B.factorial ∣ Q := by
    unfold Q modulus period
    simp only [one_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  let η := fraction d / (2 * (C : ℝ))
  have dim : 1 ≤ (C : ℝ) := by exact_mod_cast hc
  have hη : 0 < η := div_pos (Hull.frac_pos d) (by positivity)
  have small : η ≤ 1 :=
    div_le_one_of_le₀ ((Hull.frac_le_one d).trans (by linarith)) (by positivity)
  have scale : (C : ℝ) * (2 * η) = fraction d := by
    unfold η
    field_simp
  obtain ⟨K, hk, hits⟩ := flatHits flatness r Q pos η hη
  refine ⟨K, hk, ?_⟩
  intro N h T W frame split F face wide x p hx target
  have closed := frame.closedGrid split hr hb hd F
  exact closed p (face.inside hx target hc scale hη small split hb dvd pos closed
    (hits _ (sites_finite T W F Q) wide))

end GroupOptimization.GeneralDeltaIP.Gain

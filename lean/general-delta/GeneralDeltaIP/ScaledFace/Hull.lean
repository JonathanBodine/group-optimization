import GeneralDeltaIP.ScaledFace.Support

/-!
# The scaled target belongs to the residue hull

Flatness supplies a point close to the maximizing site from which
a single admissible move approaches the perturbed word. Maximality
bounds the value of this move. The perturbation pays the difference
between the perturbed word and the original target.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d C B Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
  {x : Fin N → ℝ} {u w t : Fin r → ℝ} {η : ℝ}

namespace ScaledFace

private theorem comparison {q u w t v x y z : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η)
    (gap : w ≤ u) (low : w ≤ y) (gain : t + 2 * η * (u - w) ≤ v)
    (affine : x = (1-η) * u + η * y) (step : x + q * z ≤ u)
    (target : x + (2*q+1) * z = v) : t ≤ u := by
  have loss : u - x ≤ η * (u - w) := by
    linarith only [affine, mul_le_mul_of_nonneg_left low hη]
  have extra : z ≤ η * (u - w) := by
    rcases le_total z 0 with hz | hz
    · exact hz.trans (mul_nonneg hη (sub_nonneg.mpr gap))
    exact (le_mul_of_one_le_left hz hq).trans ((le_sub_iff_add_le'.mpr step).trans loss)
  linarith only [loss, extra, gain, step, target]

theorem inside (face : ScaledFace T F d C) (hx : InFace T F d x)
    (target : realMatrix W *ᵥ x = (C : ℝ) • t) (hc : 0 < C)
    (scale : (C : ℝ) * (2 * η) = fraction d) (hη : 0 < η) (small : η ≤ 1)
    (split : Splits T W B) (hb : 0 < B) (hq : B * B.factorial ∣ Q) (pos : 0 < Q)
    (closed : ClosedGrid T W F Q) (hits : Hits (sites T W F Q) Q η) :
    t ∈ convexHull ℝ (sites T W F Q) := by
  have fin := sites_finite T W F Q
  refine Hull.support fin _ fun c ↦ ?_
  obtain ⟨u, hu, w, hw, gap, top, low⟩ := Hull.extrema fin ⟨_, zero_site T W F Q⟩ c
  obtain ⟨v, hv, gain⟩ := face.support hx target hc scale hu hw c
  obtain ⟨p, z, y, eq, hy, aff⟩ := hits u hu v
  have near : realGain ((Q : ℤ) • p) ∈ convexHull ℝ (sites T W F Q) := by
    rw [aff]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu) hy
      (sub_nonneg.mpr small) hη.le (sub_add_cancel _ _)
  have step := top _ ((closed p near).move hv eq split hb hq pos)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at step
  have cast : realGain ((Q : ℤ) • p) + (2*(Q : ℝ)+1) • realGain z = realGain v := by
    rw [← eq]
    ext
    simp [realGain]
  have price := congrArg (c ⬝ᵥ ·) cast
  have affine := congrArg (c ⬝ᵥ ·) aff
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at price affine
  exact ⟨u, hu, comparison (by exact_mod_cast pos) hη.le gap (low y hy)
    gain affine step price⟩

end ScaledFace

end GroupOptimization.GeneralDeltaIP.Gain

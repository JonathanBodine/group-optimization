import GeneralDeltaIP.InteriorHull.Move
import GeneralDeltaIP.InteriorHull.Support
import GeneralDeltaIP.ClosedGrid.Results
import GeneralDeltaIP.FaceSupport.Results

/-!
# One exchange suffices for the support comparison

Let u and w maximize and minimize a linear form on the residue words.
An interior point admits a perturbation of value twice the contracted
width. Flatness gives a residue word near u congruent to an optimizer
of the perturbed objective. Moving Q steps out of 2Q+1 towards that
optimizer still gives a residue word, so the interior value is at most
the value at u.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Hull

open Matrix Finset

private theorem estimate {q η u w x v y z t : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η)
    (gap : w ≤ u) (low : w ≤ y) (gain : t + 2 * η * (u - w) ≤ v)
    (affine : x = (1-η) * u + η * y) (step : x + q * z ≤ u)
    (target : x + (2*q+1) * z = v) : t ≤ u := by
  have h : u - x ≤ η * (u - w) := by
    nlinarith only [affine,mul_le_mul_of_nonneg_left low hη]
  have hq' : 0 < q := by linarith only [hq]
  have first : q * (v-u) ≤ (q+1) * (u-x) := by
    rw [← target]
    nlinarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ 2*q+1 by positivity)]
  have last : q * (v-u) ≤ 2*q * (η * (u - w)) :=
    (first.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hq]) (mul_nonneg hη (sub_nonneg.mpr gap)))
  apply le_of_mul_le_mul_left _ hq'
  nlinarith only [last,mul_le_mul_of_nonneg_left gain hq'.le]

theorem frac_pos (d : ℕ) : 0 < fraction d := by
  unfold fraction
  have := Nat.factorial_pos d
  positivity

theorem frac_le_one (d : ℕ) : fraction d ≤ 1 := by
  unfold fraction
  have hh : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  exact div_le_one_of_le₀ (by linarith) (by positivity)

variable {N h r d B Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {x : Fin N → ℝ}

theorem inside (stack : BoundedStack T W d) (hx : InFace T F d x)
    (split : Splits T W B) (hB : 0 < B) (hq : B * B.factorial ∣ Q) (pos : 0 < Q)
    (closed : ClosedGrid T W F Q) (hits : Hits (sites T W F Q) Q (fraction d)) :
    realMatrix W *ᵥ x ∈ convexHull ℝ (sites T W F Q) := by
  have fin := sites_finite T W F Q
  refine support fin _ fun c ↦ ?_
  obtain ⟨u,hu,w,hw,gap,top,low⟩ := extrema fin ⟨_,zero_site T W F Q⟩ c
  obtain ⟨v,hv,gain⟩ := face_support stack hx hu hw c
  obtain ⟨p,z,y,eq,hy,aff⟩ := hits u hu v
  have near : realGain ((Q : ℤ) • p) ∈ convexHull ℝ (sites T W F Q) := by
    rw [aff]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu) hy
      (sub_nonneg.mpr (frac_le_one d)) (frac_pos d).le (sub_add_cancel _ _)
  have step := top _ ((closed p near).move hv eq split hB hq pos)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at step
  have cast : realGain ((Q : ℤ) • p) + (2*(Q : ℝ)+1) • realGain z = realGain v := by
    rw [← eq]
    ext
    simp [realGain]
  have target := congrArg (c ⬝ᵥ ·) cast
  have affine := congrArg (c ⬝ᵥ ·) aff
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at target affine
  exact ⟨u,hu,estimate (by exact_mod_cast pos) (frac_pos d).le gap (low y hy)
    gain affine step target⟩

end GroupOptimization.GeneralDeltaIP.Gain.Hull

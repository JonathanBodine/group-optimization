import GeneralDeltaChallenges.GainHull

/-!
# Hitting a residue class by flatness

After translation and scaling, an integer point in the new hull gives a
point on the Q-grid with the required residue modulo 2Q+1. The uniform
width threshold only depends on the scale, since translations cancel.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {r : ℕ}

/-- The image of the original hull contains the hull of the image. -/
private theorem image_hull (S : Set (Fin r → ℝ)) (b : Fin r → ℝ) (c : ℝ) :
    convexHull ℝ ((fun y ↦ b + c • y) '' S) ⊆
      (fun y ↦ b + c • y) '' convexHull ℝ S := by
  apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  refine ⟨s • x + t • y, convex_convexHull ℝ S hx hy hs ht hst, ?_⟩
  dsimp only
  rw [smul_add, smul_add, smul_add, add_add_add_comm (s • b), ← add_smul, hst, one_smul,
    smul_comm c s, smul_comm c t]

private theorem wide_image {S : Set (Fin r → ℝ)} {H c : ℝ} (hc : 0 < c)
    (wide : Wide S (H / c)) (b : Fin r → ℝ) :
    Wide ((fun y ↦ b + c • y) '' S) H := by
  intro a ha
  obtain ⟨x, hx, y, hy, hxy⟩ := wide a ha
  refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
  dsimp only
  rw [add_sub_add_left_eq_sub, ← smul_sub, dotProduct_smul, smul_eq_mul]
  exact (div_le_iff₀' hc).mp hxy

theorem flatHits : FlatHits := by
  intro flat r Q hQ η hη
  obtain ⟨H, hH, hit⟩ := flat r
  let D : ℝ := Q * ((2 * Q + 1 : ℕ) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let c := D⁻¹ * η
  have hc : 0 < c := mul_pos (inv_pos.mpr hd) hη
  refine ⟨H / c, div_pos hH hc, ?_⟩
  intro S fin wide u hu v
  let shift := (2 * (Q : ℝ)) • realGain v
  let b := D⁻¹ • ((1 - η) • u + shift)
  let f := fun y : Fin r → ℝ ↦ b + c • y
  obtain ⟨w, hw⟩ := hit (f '' S) (fin.image f) ⟨f u, u, hu, rfl⟩ (wide_image hc wide b)
  obtain ⟨y, hy, e⟩ := image_hull S b c hw
  let p := ((2 * Q + 1 : ℕ) : ℤ) • w - (2 : ℤ) • v
  refine ⟨p, v - (Q : ℤ) • w, y, ?_, hy, ?_⟩
  · funext i
    simp [p]
    ring
  have scale : (1 - η) • u + η • y + shift = D • realGain w := by
    rw [add_right_comm, ← e]
    dsimp only [b, c]
    rw [smul_add D, mul_smul D⁻¹ η, smul_inv_smul₀ hd.ne', smul_inv_smul₀ hd.ne']
  rw [eq_sub_of_add_eq scale]
  funext i
  simp [realGain, p, D, shift]
  ring

end GroupOptimization.GeneralDeltaIP.Gain

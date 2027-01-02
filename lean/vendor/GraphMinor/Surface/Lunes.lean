-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Cap

/-!
# A polygon and its lunes in the unit disc

Take points on the unit circle at angles `θ i`, in order. The chord from one point to the next cuts a lune off the unit disc, and what is left
after all the lunes are gone is the convex polygon on the points. This file gives the facts on the polygon and the lunes that are used to turn a
vortex into a cuff in XVII (13.1).

The angles are indexed by the integers, with period `k`, so that all shifts are easy. Everything is described by the linear functions `gf μ`:
the lune at `i` is the part of the unit disc where `gf (midAngle θ i) ≥ halfCos θ i`.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

/-- The point of the unit circle at angle `s`. -/
noncomputable def eC (s : ℝ) : ℂ := (Circle.exp s : ℂ)

theorem eC_re (s : ℝ) : (eC s).re = Real.cos s := by simp [eC, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem eC_im (s : ℝ) : (eC s).im = Real.sin s := by simp [eC, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem norm_eC (s : ℝ) : ‖eC s‖ = 1 := Circle.norm_coe _

theorem exists_eC {w : ℂ} (hw : ‖w‖ = 1) : ∃ s, w = eC s := by
  refine ⟨Complex.arg w, ?_⟩
  apply Complex.ext
  · rw [eC_re, Complex.cos_arg (by intro h; simp [h] at hw), hw, div_one]
  · rw [eC_im, Complex.sin_arg, hw, div_one]

/-- The linear function that measures how far `w` goes in the direction `μ`. -/
noncomputable def gf (μ : ℝ) (w : ℂ) : ℝ := w.re * Real.cos μ + w.im * Real.sin μ

theorem gf_eC (μ s : ℝ) : gf μ (eC s) = Real.cos (s - μ) := by
  rw [gf, eC_re, eC_im, Real.cos_sub]

theorem gf_add (μ : ℝ) (a b : ℂ) : gf μ (a + b) = gf μ a + gf μ b := by
  simp only [gf, Complex.add_re, Complex.add_im]
  ring

theorem gf_smul (μ t : ℝ) (a : ℂ) : gf μ (t • a) = t * gf μ a := by
  simp only [gf, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem continuous_gf (μ : ℝ) : Continuous (gf μ) := by
  unfold gf
  fun_prop

namespace IsAngles

theorem isLinear_gf (μ : ℝ) : IsLinearMap ℝ (gf μ) := ⟨gf_add μ, fun t a => gf_smul μ t a⟩

end IsAngles

/-- A straight segment is a line. -/
theorem isLineWithEnds_segment {a b : ℂ} (hab : a ≠ b) : IsLineWithEnds (segment ℝ a b) a b := by
  let f : unitInterval → ℂ := fun t => AffineMap.lineMap a b (t : ℝ)
  have hc : Continuous f := by
    apply AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hi : Function.Injective f := fun x y he => by
    have := (AffineMap.lineMap_injective ℝ hab) he
    exact Subtype.ext this
  have hr : range f = segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hem := hc.isClosedEmbedding hi
  refine ⟨hem.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), ?_, ?_⟩
  · show f 0 = a
    simp [f]
  · show f 1 = b
    simp [f]

end GraphMinor.Surface

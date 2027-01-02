-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.ArcDisc

/-!
# A thin disc around a line

Let `L` be a line with ends `u, v` in a closed surface, and let `Z` be a closed set that meets `L` only at its ends. Then there is a closed disc around `L` that meets `Z` only at `u, v`, with `u, v` on its boundary and the rest of `L` inside (`exists_edge_lens`). The line cuts the disc into two sides, each connected and each with all of `L` in its closure.

We make `L` straight with `exists_stripChart`, and take the region between two graphs over `L`, of height at most half the distance to `Z`. Its image of the unit disc is `lensMap`.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric Complex

local notation "𝕀" => unitInterval

/-- A map of the unit disc onto the region of height `w` over the real line. -/
noncomputable def lensMap (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  (z.re : ℂ) + (w z.re * (z.im / Real.sqrt (1 - z.re ^ 2)) : ℝ) * I

theorem lensMap_re (w : ℝ → ℝ) (z : ℂ) : (lensMap w z).re = z.re := by
  simp [lensMap]

theorem lensMap_im (w : ℝ → ℝ) (z : ℂ) : (lensMap w z).im = w z.re * (z.im / Real.sqrt (1 - z.re ^ 2)) := by
  simp [lensMap]

theorem abs_ratio_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : |z.im / Real.sqrt (1 - z.re ^ 2)| ≤ 1 := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h2 : ‖z‖ ≤ 1 := by simpa using hz
    have h3 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h3
    nlinarith [norm_nonneg z]
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
  exact Real.abs_le_sqrt (by linarith)

theorem continuousOn_lensMap {w : ℝ → ℝ} (hw : Continuous w) (h1 : w 1 = 0) (hm : w (-1) = 0) : ContinuousOn (lensMap w) (closedBall 0 1) := by
  have hb : ContinuousOn (fun z : ℂ => w z.re * (z.im / Real.sqrt (1 - z.re ^ 2))) (closedBall 0 1) := fun z hz => by
    by_cases hre : z.re ^ 2 < 1
    · have hne : Real.sqrt (1 - z.re ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun z : ℂ => Real.sqrt (1 - z.re ^ 2)) z := by fun_prop
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) h2 hne)
    · have hz1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have h2 : ‖z‖ ≤ 1 := by simpa using hz
        have h3 := Complex.sq_norm z
        rw [Complex.normSq_apply] at h3
        nlinarith [norm_nonneg z]
      have hre2 : z.re = 1 ∨ z.re = -1 := by
        have h4 : (z.re - 1) * (z.re + 1) = 0 := by nlinarith [sq_nonneg z.im]
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      have hw0 : w z.re = 0 := by
        rcases hre2 with h | h <;> rw [h]
        · exact h1
        · exact hm
      rw [ContinuousWithinAt, hw0, zero_mul]
      have hc : ContinuousAt (fun z : ℂ => w z.re) z := by fun_prop
      refine squeeze_zero_norm' ?_ (show Filter.Tendsto (fun x : ℂ => ‖w x.re‖) (𝓝[closedBall 0 1] z) (𝓝 0) from ?_)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [norm_mul]
        have h5 : ‖x.im / Real.sqrt (1 - x.re ^ 2)‖ ≤ 1 := by
          rw [Real.norm_eq_abs]
          exact abs_ratio_le hx
        nlinarith [norm_nonneg (w x.re)]
      · have h2 : Filter.Tendsto (fun x : ℂ => w x.re) (𝓝 z) (𝓝 0) := by
          have := hc.tendsto
          rwa [hw0] at this
        exact (h2.norm.mono_left nhdsWithin_le_nhds).trans (by simp)
  have hl : ContinuousOn (fun z : ℂ => ((z.re : ℂ) + ((w z.re * (z.im / Real.sqrt (1 - z.re ^ 2)) : ℝ) : ℂ) * I)) (closedBall 0 1) :=
    ContinuousOn.add (by fun_prop) ((continuous_ofReal.comp_continuousOn hb).mul continuousOn_const)
  exact hl

theorem re_sq_add_im_sq_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have h2 : ‖z‖ ≤ 1 := by simpa using hz
  have h3 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h3
  nlinarith [norm_nonneg z]

theorem eq_one_or_of_re {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : ¬ z.re ∈ Ioo (-1 : ℝ) 1) : z = 1 ∨ z = -1 := by
  have h1 := re_sq_add_im_sq_le hz
  have h2 : z.re ≤ -1 ∨ 1 ≤ z.re := by
    by_contra hc
    push Not at hc
    exact h ⟨hc.1, hc.2⟩
  rcases h2 with h2 | h2
  · right
    have h3 : z.re = -1 := by nlinarith [sq_nonneg z.im]
    have h4 : z.im = 0 := by
      rw [h3] at h1
      nlinarith [sq_nonneg z.im]
    exact Complex.ext (by simpa using h3) (by simpa using h4)
  · left
    have h3 : z.re = 1 := by nlinarith [sq_nonneg z.im]
    have h4 : z.im = 0 := by
      rw [h3] at h1
      nlinarith [sq_nonneg z.im]
    exact Complex.ext (by simpa using h3) (by simpa using h4)

theorem re_mem_Ioo_sqrt {z : ℂ} (h : z.re ∈ Ioo (-1 : ℝ) 1) : 0 < Real.sqrt (1 - z.re ^ 2) :=
  Real.sqrt_pos.mpr (by nlinarith [h.1, h.2])

section plane

variable {Z : Set ℂ}

/-- The height of the lens. -/
noncomputable def lensW (Z : Set ℂ) (s : ℝ) : ℝ := infDist (s : ℂ) Z / 2

theorem lensW_pos (hZ : IsClosed Z) (hne : Z.Nonempty) {s : ℝ} (hs : (s : ℂ) ∉ Z) : 0 < lensW Z s := by
  have := (hZ.notMem_iff_infDist_pos hne).mp hs
  unfold lensW
  positivity

theorem lensMap_notMem (hZ : IsClosed Z) (hne : Z.Nonempty) (hs : ∀ s ∈ Ioo (-1 : ℝ) 1, (s : ℂ) ∉ Z) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hr : z.re ∈ Ioo (-1 : ℝ) 1) : lensMap (lensW Z) z ∉ Z := fun hin => by
  have hpos := lensW_pos hZ hne (hs _ hr)
  have h1 : infDist (z.re : ℂ) Z ≤ dist (z.re : ℂ) (lensMap (lensW Z) z) := infDist_le_dist_of_mem hin
  have h2 : dist (z.re : ℂ) (lensMap (lensW Z) z) ≤ lensW Z z.re := by
    have h3 : (z.re : ℂ) - lensMap (lensW Z) z = -(((lensW Z z.re * (z.im / Real.sqrt (1 - z.re ^ 2)) : ℝ) : ℂ) * I) := by
      simp [lensMap]
    rw [dist_eq_norm, h3, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs]
    nlinarith [abs_ratio_le hz]
  have e : lensW Z z.re = infDist (z.re : ℂ) Z / 2 := rfl
  rw [e] at hpos h2
  linarith

theorem injOn_lensMap (hZ : IsClosed Z) (hne : Z.Nonempty) (hs : ∀ s ∈ Ioo (-1 : ℝ) 1, (s : ℂ) ∉ Z) : InjOn (lensMap (lensW Z)) (closedBall 0 1) := fun z hz z' hz' he => by
  have h1 : z.re = z'.re := by rw [← lensMap_re (lensW Z) z, he, lensMap_re]
  by_cases hr : z.re ∈ Ioo (-1 : ℝ) 1
  · have h2 := congrArg Complex.im he
    rw [lensMap_im, lensMap_im, ← h1] at h2
    have hpos := lensW_pos hZ hne (hs _ hr)
    have h3 := mul_left_cancel₀ hpos.ne' h2
    rw [div_left_inj' (re_mem_Ioo_sqrt hr).ne'] at h3
    exact Complex.ext h1 h3
  · rcases eq_one_or_of_re hz hr with rfl | rfl <;> rcases eq_one_or_of_re hz' (h1 ▸ hr) with rfl | rfl <;> first | rfl | (norm_num at h1)

end plane

/-- A continuous injective map on a closed disc gives a closed disc. -/
theorem IsClosedDisc.image_injOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {Δ : Set X} (hΔ : IsClosedDisc Δ) {f : X → Y} (hf : ContinuousOn f Δ)
    (hi : InjOn f Δ) : IsClosedDisc (f '' Δ) ∧ discBd (f '' Δ) = f '' discBd Δ := by
  classical
  have hcΔ : CompactSpace Δ := by
    obtain ⟨e⟩ := id hΔ
    have : CompactSpace ClosedUnitDisc := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact e.compactSpace
  obtain ⟨e₀⟩ := id hΔ
  let x₀ : Δ := e₀ ⟨0, by simp [ClosedUnitDisc]⟩
  let g : Δ → f '' Δ := fun x => ⟨f x.1, x.1, x.2, rfl⟩
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have hb : Function.Bijective g := ⟨fun x y h => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h)), fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let e : Δ ≃ₜ f '' Δ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) hg
  let f' : Y → X := fun y => if h : y ∈ f '' Δ then (e.symm ⟨y, h⟩).1 else x₀.1
  have hf' : ContinuousOn f' (f '' Δ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (f '' Δ).domRestrict f' = fun y => (e.symm y).1 := by
      funext y
      exact dif_pos y.2
    rw [he]
    exact continuous_subtype_val.comp e.symm.continuous
  refine hΔ.image hf hf' fun x hx => ?_
  have h1 : f x ∈ f '' Δ := ⟨x, hx, rfl⟩
  have h2 : e ⟨x, hx⟩ = ⟨f x, h1⟩ := rfl
  have h3 : e.symm ⟨f x, h1⟩ = ⟨x, hx⟩ := by rw [← h2, e.symm_apply_apply]
  show f' (f x) = x
  rw [show f' (f x) = (e.symm ⟨f x, h1⟩).1 from dif_pos h1, h3]

theorem lensMap_real {w : ℝ → ℝ} (s : ℝ) : lensMap w s = s := by
  apply Complex.ext
  · simp [lensMap]
  · simp [lensMap]


end GraphMinor.Surface

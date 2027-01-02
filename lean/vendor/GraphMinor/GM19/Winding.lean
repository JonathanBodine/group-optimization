-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM19.CircleLift

/-!
# Winding of plane curves

We measure how far a curve in the punctured plane turns around the origin, as the change of a continuous angle along the curve. No part of
Mathlib gives this for curves that are only continuous, and the orientation of the plane in `GM19/PlaneOrientation.lean` needs it.

Three facts carry the weight. A loop near a loop turns as far (`turn_eq_of_near`), so the turning of a loop does not change along a
homotopy (`turn_eq_of_homotopy`). A loop far from the point does not turn (`turn_eq_zero_of_far`). And two arcs with the same ends turn
equally around a point that can be joined to a far point without meeting them (`turn_eq_of_path`).
-/

@[expose] public section

namespace GraphMinor.GM19

open Set Metric Topology Filter

/-- `L` is a continuous angle of the curve `g`. -/
def IsAngle (g : ℝ → ℂ) (L : ℝ → ℝ) : Prop :=
  Continuous L ∧ ∀ t, g t = ‖g t‖ * Complex.exp (L t * Complex.I)

theorem exists_isAngle {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) : ∃ L, IsAngle g L := by
  have hn : ∀ t, ‖g t‖ ≠ 0 := fun t => norm_ne_zero_iff.mpr (h0 t)
  let f : ℝ → Circle := fun t => ⟨((‖g t‖ : ℝ) : ℂ)⁻¹ * g t, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk]
    show _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (hn t)]⟩
  have hf : Continuous f := by
    refine continuous_induced_rng.mpr ?_
    show Continuous fun t => ((‖g t‖ : ℝ) : ℂ)⁻¹ * g t
    exact (Continuous.inv₀ (Complex.continuous_ofReal.comp hg.norm) fun t => Complex.ofReal_ne_zero.mpr (hn t)).mul hg
  obtain ⟨L, hL, hl⟩ := exists_circle_lift_map ⟨f, hf⟩
  refine ⟨L, hL, fun t => ?_⟩
  have h1 := congrArg (fun c : Circle => (c : ℂ)) (hl t)
  simp only [Circle.coe_exp, ContinuousMap.coe_mk] at h1
  rw [h1]
  show g t = _ * (((‖g t‖ : ℝ) : ℂ)⁻¹ * g t)
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hn t)), one_mul]

theorem IsAngle.exp_eq {g : ℝ → ℂ} {L M : ℝ → ℝ} (hL : IsAngle g L) (hM : IsAngle g M) (h0 : ∀ t, g t ≠ 0) (t : ℝ) :
    Circle.exp (L t) = Circle.exp (M t) := by
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  have hn : ((‖g t‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h0 t))
  exact mul_left_cancel₀ hn ((hL.2 t).symm.trans (hM.2 t))

theorem IsAngle.diff {g : ℝ → ℂ} {L M : ℝ → ℝ} (hL : IsAngle g L) (hM : IsAngle g M) (h0 : ∀ t, g t ≠ 0) (s t : ℝ) :
    L t - L s = M t - M s := by
  have := lift_diff_const hL.1 hM.1 (hL.exp_eq hM h0) s t
  linarith

/-- How far the curve `g` turns from time `s` to time `t`. -/
noncomputable def turn (g : ℝ → ℂ) (s t : ℝ) : ℝ :=
  open Classical in if h : ∃ L, IsAngle g L then h.choose t - h.choose s else 0

theorem IsAngle.turn_eq {g : ℝ → ℂ} {L : ℝ → ℝ} (hL : IsAngle g L) (h0 : ∀ t, g t ≠ 0) (s t : ℝ) :
    turn g s t = L t - L s := by
  have h : ∃ L, IsAngle g L := ⟨L, hL⟩
  rw [turn, dif_pos h]
  exact h.choose_spec.diff hL h0 s t

theorem IsAngle.mul {g k : ℝ → ℂ} {L M : ℝ → ℝ} (hL : IsAngle g L) (hM : IsAngle k M) :
    IsAngle (fun t => g t * k t) fun t => L t + M t := by
  refine ⟨hL.1.add hM.1, fun t => ?_⟩
  show g t * k t = ((‖g t * k t‖ : ℝ) : ℂ) * Complex.exp (((L t + M t : ℝ) : ℂ) * Complex.I)
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  conv_lhs => rw [hL.2 t, hM.2 t]
  ring

/-- A loop near a loop turns as far. -/
theorem turn_eq_of_near {g k : ℝ → ℂ} (hg : Continuous g) (hk : Continuous k) (h0 : ∀ t, g t ≠ 0) (hn : ∀ t, ‖k t - g t‖ < ‖g t‖)
    {s t : ℝ} (hgs : g s = g t) (hks : k s = k t) : turn k s t = turn g s t := by
  have h0k : ∀ t, k t ≠ 0 := fun t ht => by
    have := hn t
    rw [ht, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  let r : ℝ → ℂ := fun t => k t / g t
  have hr : Continuous r := hk.div hg h0
  have hre : ∀ t, r t ∈ Complex.slitPlane := fun t => by
    left
    have h1 : ‖r t - 1‖ < 1 := by
      have : r t - 1 = (k t - g t) / g t := by
        simp only [r]
        field_simp [h0 t]
      rw [this, norm_div, div_lt_one (norm_pos_iff.mpr (h0 t))]
      exact hn t
    have h2 := Complex.abs_re_le_norm (r t - 1)
    have h3 := abs_lt.mp (lt_of_le_of_lt h2 h1)
    simp only [Complex.sub_re, Complex.one_re] at h3
    linarith [h3.1]
  have ha : IsAngle r fun t => Complex.arg (r t) :=
    ⟨continuous_iff_continuousAt.mpr fun t => (Complex.continuousAt_arg (hre t)).comp hr.continuousAt,
      fun t => (Complex.norm_mul_exp_arg_mul_I (r t)).symm⟩
  obtain ⟨L, hL⟩ := exists_isAngle hg h0
  have hm := hL.mul ha
  have he : (fun t => g t * r t) = k := by
    funext t
    simp only [r]
    field_simp [h0 t]
  rw [he] at hm
  rw [hm.turn_eq h0k, hL.turn_eq h0]
  have : r s = r t := by simp only [r, hgs, hks]
  rw [this]
  ring

/-- The turning of a loop does not change along a homotopy. The compact set `K` of times sees all values of each loop. -/
theorem turn_eq_of_homotopy {H : ℝ → ℝ → ℂ} (hH : Continuous fun q : ℝ × ℝ => H q.1 q.2) (h0 : ∀ u t, H u t ≠ 0) {K : Set ℝ} (hK : IsCompact K)
    (hv : ∀ t, ∃ t' ∈ K, ∀ u, H u t = H u t') {s t : ℝ} (hl : ∀ u, H u s = H u t) (a b : ℝ) : turn (H a) s t = turn (H b) s t := by
  have hcts : ∀ u, Continuous (H u) := fun u => hH.comp (Continuous.prodMk_right u)
  have hloc : IsLocallyConstant fun u => turn (H u) s t := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u₀ => ?_
    by_cases hne : K.Nonempty
    swap
    · refine Filter.Eventually.of_forall fun u => ?_
      obtain ⟨t', ht', -⟩ := hv 0
      exact absurd ⟨t', ht'⟩ hne
    obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn hne (hcts u₀).norm.continuousOn
    have hδ : 0 < ‖H u₀ t₀‖ := norm_pos_iff.mpr (h0 _ _)
    have hev : ∀ᶠ u in 𝓝 u₀, ∀ t' ∈ K, ‖H u t' - H u₀ t'‖ < ‖H u₀ t₀‖ := by
      refine hK.eventually_forall_of_forall_eventually fun t' _ => ?_
      have hc : Continuous fun q : ℝ × ℝ => ‖H q.1 q.2 - H u₀ q.2‖ := (hH.sub ((hcts u₀).comp continuous_snd)).norm
      have h1 : Tendsto (fun q : ℝ × ℝ => ‖H q.1 q.2 - H u₀ q.2‖) (𝓝 (u₀, t')) (𝓝 ‖H u₀ t' - H u₀ t'‖) := hc.tendsto (u₀, t')
      rw [sub_self, norm_zero] at h1
      exact h1.eventually (gt_mem_nhds hδ)
    filter_upwards [hev] with u hu
    refine turn_eq_of_near (hcts u₀) (hcts u) (h0 u₀) (fun y => ?_) (hl u₀) (hl u)
    obtain ⟨t', ht', e⟩ := hv y
    rw [e u, e u₀]
    exact lt_of_lt_of_le (hu t' ht') (hmin ht')
  exact hloc.apply_eq_of_preconnectedSpace a b

end GraphMinor.GM19

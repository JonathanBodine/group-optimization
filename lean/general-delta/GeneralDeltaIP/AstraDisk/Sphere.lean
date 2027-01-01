import GeneralDeltaChallenges.AstraDiskSphere

/-! # Chart changes on the compactified plane -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


open scoped Classical in
private def flipAt (c : Plane) (z : Sphere) : Sphere :=
  z.elim c fun x ↦ if x = c then ∞ else ↑(inversion c 1 x)

private lemma flipAt_other {c x : Plane} (h : x ≠ c) :
    flipAt c ↑x = ↑(inversion c 1 x) := by simp [flipAt, h]

private lemma flipAt_center (c : Plane) : flipAt c ↑c = ∞ := by simp [flipAt]

private lemma flipAt_involutive (c : Plane) : Function.Involutive (flipAt c) := by
  refine OnePoint.forall.mpr ⟨flipAt_center c, fun x ↦ ?_⟩
  by_cases h : x = c
  · rw [h, flipAt_center]
    rfl
  · rw [flipAt_other h, flipAt_other (mt (inversion_eq_center one_ne_zero).mp h),
      inversion_inversion c one_ne_zero]

private lemma flipAt_continuous (c : Plane) : Continuous (flipAt c) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
  constructor
  · have ht : Tendsto (inversion c 1) (cocompact Plane) (𝓝 c) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [dist_inversion_center, one_pow, one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_dist_right_cocompact_atTop c))
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp ht).congr'
    filter_upwards [isCompact_singleton (x := c) |>.compl_mem_cocompact] with x hx
    exact (flipAt_other hx).symm
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = c
    · subst x
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, flipAt_center]
      have ht := OnePoint.tendsto_coe_infty (X := Plane)
      rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact] at ht
      apply (ht.comp (tendsto_inversion_nhdsNE_center_cobounded (c := c) one_ne_zero)).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (flipAt_other hy).symm
    · have hi : ContinuousAt (inversion c 1) x :=
        continuousAt_const.inversion continuousAt_const continuousAt_id hx
      apply (OnePoint.continuous_coe.continuousAt.comp hi).congr
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact (flipAt_other hy).symm

def inversionChart (c : Plane) : Sphere ≃ₜ Sphere where
  toFun := flipAt c
  invFun := flipAt c
  left_inv := flipAt_involutive c
  right_inv := flipAt_involutive c
  continuous_toFun := flipAt_continuous c
  continuous_invFun := flipAt_continuous c

lemma movePole (p : Sphere) : ∃ e : Sphere ≃ₜ Sphere, e p = ∞ := by
  induction p using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe x => exact ⟨inversionChart x, flipAt_center x⟩

def finiteChart (E : Type) [TopologicalSpace E] : E ≃ₜ ↥({∞}ᶜ : Set (OnePoint E)) :=
  OnePoint.isOpenEmbedding_coe.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr OnePoint.compl_infty.symm)

lemma Jordan.proper {C : Set Sphere} (hC : Jordan C) : ∃ x, x ∉ C := by
  by_contra! h
  have he : C = univ := eq_univ_of_forall h
  let q : OnePoint ℝ ≃ₜ Rim := onePointEquivSphereOfFinrankEq (by simp)
  let e : Sphere ≃ₜ OnePoint ℝ :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr he.symm)).trans
      (hC.some.trans q.symm)
  obtain ⟨m, hm⟩ := movePole (e.symm ∞)
  let a := m.symm.trans e
  have ha : a ∞ = ∞ := by
    change e (m.symm ∞) = ∞
    rw [← m.eq_symm_apply.mpr hm, e.apply_symm_apply]
  have him : a '' {∞}ᶜ = {∞}ᶜ := by rw [a.image_compl, image_singleton, ha]
  let f := (finiteChart Plane).trans <|
    ((a.image _).trans (Homeomorph.setCongr him)).trans (finiteChart ℝ).symm
  have hc := (isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) (f.symm 0)).image f f.continuous.continuousOn
  rw [f.image_compl, image_singleton, f.apply_symm_apply] at hc
  exact (hc.isPreconnected.ordConnected.out (show (-1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by simp)
    (show (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by simp) (show (0 : ℝ) ∈ Icc (-1) 1 by simp)) rfl


abbrev south : Set Sphere := OnePoint.some '' ball (0 : Plane) 1
abbrev equator : Set Sphere := OnePoint.some '' Rim
abbrev mirror := inversionChart 0

lemma mirror_fixes {x : Sphere} (hx : x ∈ equator) : mirror x = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy0 : y ≠ 0 := by rintro rfl; simp [Rim] at hy
  exact (flipAt_other hy0).trans (congrArg OnePoint.some (inversion_of_mem_sphere hy))

lemma south_open : IsOpen south := OnePoint.isOpen_image_coe.mpr isOpen_ball

lemma south_connected : IsConnected south :=
  ((convex_ball (0 : Plane) 1).isConnected (nonempty_ball.mpr one_pos)).image _
    OnePoint.continuous_coe.continuousOn

lemma closure_south : closure south = OnePoint.some '' UnitDisk := by
  apply Set.Subset.antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩)
  · rw [show UnitDisk = closure (ball (0 : Plane) 1) from (closure_ball _ one_ne_zero).symm]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

lemma frontier_south : frontier south = equator := by
  rw [south_open.frontier_eq, closure_south]
  change (OnePoint.some '' UnitDisk) \ (OnePoint.some '' ball _ _) = _
  rw [← image_sdiff OnePoint.coe_injective, closedBall_sdiff_ball]

lemma south_mirror : mirror '' south = (closure south)ᶜ := by
  rw [closure_south]
  ext z
  rw [mirror.image_eq_preimage_symm, mem_preimage]
  induction z using OnePoint.rec with
  | infty =>
    have hm : mirror.symm ∞ = ↑(0 : Plane) := rfl
    rw [hm]
    exact iff_of_true ⟨0, mem_ball_self one_pos, rfl⟩ OnePoint.infty_notMem_image_coe
  | coe x =>
    by_cases hx : x = 0
    · subst x
      rw [show mirror.symm ↑(0 : Plane) = ∞ from flipAt_center _]
      exact iff_of_false OnePoint.infty_notMem_image_coe
        (fun h ↦ h ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
    · have hm : mirror.symm ↑x = ↑(inversion 0 1 x) := flipAt_other hx
      rw [hm, mem_compl_iff, OnePoint.coe_injective.mem_set_image, OnePoint.coe_injective.mem_set_image,
        mem_closedBall, not_le, mem_ball,
        dist_inversion_center, div_lt_iff₀ (dist_pos.mpr hx)]
      simp

lemma interior_closure_south : interior (closure south) = south := by
  rw [← compl_compl (interior _), ← closure_compl, ← south_mirror, ← mirror.image_closure]
  rw [show closure south = (mirror '' south)ᶜ by rw [south_mirror, compl_compl],
    mirror.image_compl, compl_compl, image_image]
  simp only [show (fun a ↦ mirror (mirror a)) = id from funext (flipAt_involutive _),
    image_id]

end GroupOptimization.GeneralDeltaIP.Astra.Disk

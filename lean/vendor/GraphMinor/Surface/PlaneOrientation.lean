-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM19.Winding
public import GraphMinor.Surface.Cap

/-!
# The orientation of the plane

We orient the plane. The direction of the boundary of a closed disc `Δ` is the one that turns positively around the points inside `Δ`.

By the Schoenflies theorem a parametrization of `bd(Δ)` extends to a homeomorphism `G` of the plane. If the boundary did not turn around
`G 0`, then it would be null-homotopic off `G 0`, and `G⁻¹` would make the unit circle null-homotopic off `0`, which it is not
(`wind_ne_zero`).

The heart is `wind_eq_of_nested`. Let `Δ₁ ⊆ Δ₂` be discs and let `a, b, c` be common boundary points. Take `z` inside `Δ₁`. The arc of
`bd(Δ₁)` from `a` to `b` and the arc of `bd(Δ₂)` from `a` to `b` miss `c`. So they miss a path from `z` to `c` inside `Δ₁`, followed by a
path from `c` to a far point outside `Δ₂`. Hence the two arcs turn equally around `z`, and adding up the three pairs of arcs shows that
the two boundaries turn equally around `z`.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Metric Topology Filter GraphMinor.GM19

theorem isManifoldPoint_complex (x : ℂ) : IsManifoldPoint x := by
  obtain ⟨e⟩ := exists_homeomorph_ball x one_pos
  have : IsInteriorPoint x := ⟨ball x 1, isOpen_ball, mem_ball_self one_pos, ⟨e⟩⟩
  exact this.isManifoldPoint

/-! ### Cyclic order on the circle -/

/-- The positive cyclic order of three points of the circle: going around from `a` in the positive
direction, we reach `b` before `c`, and both before coming back to `a`. -/
def CircleCyclic (a b c : Circle) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 2 * Real.pi ∧ b = a * Circle.exp s ∧ c = a * Circle.exp t

/-! ### Winding and positive parametrizations in `ℂ` -/

/-- How far a parametrized closed curve turns around `z`. -/
noncomputable def wind (φ : Circle → ℂ) (z : ℂ) : ℝ :=
  turn (fun t => φ (Circle.exp t) - z) 0 (2 * Real.pi)

theorem isAngle_exp : IsAngle (fun t => ((Circle.exp t : Circle) : ℂ)) fun t => t := by
  refine ⟨continuous_id, fun t => ?_⟩
  show ((Circle.exp t : Circle) : ℂ) = _
  rw [Circle.norm_coe, Circle.coe_exp]
  simp

/-- A parametrization of the boundary of a plane disc extends to a homeomorphism of the plane. -/
theorem exists_plane_extension {Δ : Set ℂ} (hΔ : IsClosedDisc Δ) {φ : Circle → ℂ}
    (hc : Continuous φ) (hi : Function.Injective φ) (hr : range φ = discBd Δ) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ w : Circle, G w = φ w) ∧ G '' closedBall 0 1 = Δ := by
  classical
  let f : Circle → discBd Δ := fun w => ⟨φ w, by rw [← hr]; exact mem_range_self w⟩
  have hfb : Function.Bijective f := ⟨fun a b h => hi (congrArg Subtype.val h), fun x => by
    obtain ⟨w, hw⟩ : x.1 ∈ range φ := by rw [hr]; exact x.2
    exact ⟨w, Subtype.ext hw⟩⟩
  have hfc : Continuous f := hc.subtype_mk _
  let ψ : Circle ≃ₜ discBd Δ := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have hmem : ∀ w : Circle, (w : ℂ) ∈ sphere (0 : ℂ) 1 := fun w => by simp
  have hm' : ∀ x : sphere (0 : ℂ) 1, x.1 ∈ Submonoid.unitSphere ℂ := fun x => x.2
  let ρ : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun w => ⟨w, hmem w⟩
      invFun := fun x => ⟨x.1, hm' x⟩
      left_inv := fun w => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_induced_dom).subtype_mk _
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  obtain ⟨h, k, m, hh⟩ := exists_bdMatch (ρ.symm.trans ψ)
  obtain ⟨Ψ, hΨ, hin⟩ := exists_plane_homeomorph ⟨ρ⟩ ⟨ψ⟩ m
  refine ⟨Ψ, fun w => ?_, ?_⟩
  · rw [hΨ (hmem w)]
    exact hh (ρ w)
  · rw [eq_closedInner_of_discBd ⟨ρ⟩ isClosedDisc_closedBall.1 isClosedDisc_closedBall.2, hin]
    exact (eq_closedInner_of_discBd ⟨ψ⟩ hΔ rfl).symm

theorem exists_mem_period (t : ℝ) :
    ∃ t' ∈ Icc 0 (2 * Real.pi), ∃ n : ℤ, t' = t - n • (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have ho := toIcoMod_mem_Ico hpi 0 t
  rw [zero_add] at ho
  exact ⟨toIcoMod hpi 0 t, Ico_subset_Icc_self ho, _, (self_sub_toIcoDiv_zsmul hpi 0 t).symm⟩

/-- The boundary turns equally around any two points inside. -/
theorem wind_eq_of_ball (G : ℂ ≃ₜ ℂ) {φ : Circle → ℂ} (hc : Continuous φ)
    (hG : ∀ w : Circle, G w = φ w) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    wind φ (G a) = wind φ (G b) := by
  let cl : ℝ → ℝ := fun u => max 0 (min u 1)
  have hcl : Continuous cl := by fun_prop
  have hcl' : ∀ u, cl u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let l : ℝ → ℂ := fun u => a + ((cl u : ℝ) : ℂ) * (b - a)
  have hl : Continuous l :=
    continuous_const.add ((Complex.continuous_ofReal.comp hcl).mul continuous_const)
  have hlin : ∀ u, l u ∈ ball (0 : ℂ) 1 := fun u => by
    have h := (convex_ball (0 : ℂ) 1).add_smul_sub_mem ha hb (hcl' u)
    rwa [Complex.real_smul] at h
  have hcoe : Continuous fun t : ℝ => Circle.exp t := Circle.exp.continuous
  let H : ℝ → ℝ → ℂ := fun u t => φ (Circle.exp t) - G (l u)
  have hH : Continuous fun q : ℝ × ℝ => H q.1 q.2 :=
    (hc.comp (hcoe.comp continuous_snd)).sub (G.continuous.comp (hl.comp continuous_fst))
  have hne : ∀ u t, H u t ≠ 0 := fun u t h => by
    have h1 := sub_eq_zero.mp h
    rw [← hG] at h1
    have h2 := G.injective h1
    have h3 := hlin u
    rw [← h2, mem_ball_zero_iff, Circle.norm_coe] at h3
    exact lt_irrefl _ h3
  have hper : ∀ u, Function.Periodic (H u) (2 * Real.pi) := fun u t => by
    simp only [H, exp_add_two_pi]
  have hv : ∀ t, ∃ t' ∈ Icc 0 (2 * Real.pi), ∀ u, H u t = H u t' := fun t => by
    obtain ⟨t', ht', n, rfl⟩ := exists_mem_period t
    exact ⟨_, ht', fun u => ((hper u).sub_zsmul_eq n).symm⟩
  have hhom := turn_eq_of_homotopy hH hne isCompact_Icc hv (s := 0) (t := 2 * Real.pi) (fun u => by
    have := hper u 0
    rw [zero_add] at this
    exact this.symm) 0 1
  have h0 : l 0 = a := by simp [l, cl]
  have h1 : l 1 = b := by simp [l, cl]
  simp only [H, h0, h1] at hhom
  exact hhom

theorem image_sphere_of_extension (G : ℂ ≃ₜ ℂ) {φ : Circle → ℂ} (hG : ∀ w : Circle, G w = φ w) :
    G '' sphere 0 1 = range φ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hm : z ∈ Submonoid.unitSphere ℂ := hz
    exact ⟨⟨z, hm⟩, (hG _).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, by simp, hG w⟩

/-! ### Complex conjugation and `EuclideanPlane` clockwise orientation -/

/-- A circle homeomorphism `φ : Circle ≃ₜ C` onto the boundary of a closed disc `D` in
`EuclideanPlane` has the plane's positive ("clockwise" in Graph Minors IX, Section 1, page 42)
orientation if its winding around every interior point of `D` (transferred to `ℂ` via
`complexPlane.symm`) is positive. -/
def IsClockwiseDiscHomeo (D : Set EuclideanPlane) {C : Set EuclideanPlane}
    (φ : Circle ≃ₜ C) : Prop :=
  ∀ x ∈ interior D, 0 < wind (fun w => complexPlane.symm (φ w).1) (complexPlane.symm x)

protected theorem subBd_eq_frontier {S : Type*} [TopologicalSpace S] (A : Set S) :
    subBd A = frontier A := by
  rw [subBd, ← compl_eq_univ_sdiff, frontier_eq_closure_inter_closure]

theorem subBd_eq_discBd_complex {Δ : Set ℂ} (hΔ : IsClosedDisc Δ) :
    subBd Δ = discBd Δ := by
  obtain ⟨φ₀⟩ := hΔ.isOArc_discBd
  let φ : Circle → ℂ := fun w => (φ₀ w).1
  have hc : Continuous φ := continuous_subtype_val.comp φ₀.continuous
  have hi : Function.Injective φ := fun a b h => φ₀.injective (Subtype.ext h)
  have hr : range φ = discBd Δ := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (φ₀ w).2, fun hz => ⟨φ₀.symm ⟨z, hz⟩, by simp [φ]⟩⟩
  obtain ⟨G, hG, hD⟩ := exists_plane_extension hΔ hc hi hr
  have hfr : frontier Δ = G '' sphere 0 1 := by
    rw [← hD, ← G.image_frontier, frontier_closedBall 0 one_ne_zero]
  rw [Surface.subBd_eq_frontier, hfr, image_sphere_of_extension G hG, hr]

end GraphMinor.Surface

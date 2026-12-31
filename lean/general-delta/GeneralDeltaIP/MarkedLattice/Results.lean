import GeneralDeltaIP.ThinPacking.Lattice
import GeneralDeltaIP.Flatness.Results

/-!
# A small lift with a prescribed nonzero pairing modulo p

Flatness applied to the image of the sites under `y ↦ (τ y - b) / p`
hits the class of any integral vector `b` in the dilated hull. Choosing
a coordinate vector detects a coefficient of the marking row modulo `p`.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

/-- The width threshold is independent of the chosen residue class. -/
private theorem residue_hit (r p : ℕ) (hp : 0 < p) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Set (Fin r → ℝ), S.Finite → S.Nonempty → Wide S K →
      ∀ b : Fin r → ℤ, ∃ (y : Fin r → ℝ) (z : Fin r → ℤ),
        y ∈ convexHull ℝ S ∧ τ • y = realGain ((p : ℤ) • z + b) := by
  obtain ⟨H, hH, hit⟩ := flatness r
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc := mul_pos (inv_pos.mpr hp') hτ
  refine ⟨_, div_pos hH hc, ?_⟩
  intro S fin ne wide b
  let f : (Fin r → ℝ) →ᵃ[ℝ] (Fin r → ℝ) :=
    (p : ℝ)⁻¹ • (τ • AffineMap.id ℝ _ - AffineMap.const ℝ _ (realGain b))
  have imageWide : Wide (f '' S) H := by
    intro a ha
    obtain ⟨x, hx, y, hy, hxy⟩ := wide a ha
    refine ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, ?_⟩
    change H ≤ realGain a ⬝ᵥ
      ((p : ℝ)⁻¹ • (τ • x - realGain b) - (p : ℝ)⁻¹ • (τ • y - realGain b))
    rw [← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, ← mul_smul,
      dotProduct_smul, smul_eq_mul]
    exact (div_le_iff₀' hc).mp hxy
  obtain ⟨z, hz⟩ := hit _ (fin.image f) (ne.image f) imageWide
  rw [← f.image_convexHull] at hz
  obtain ⟨y, hy, eq⟩ := hz
  change (p : ℝ)⁻¹ • (τ • y - realGain b) = realGain z at eq
  have he := congrArg ((p : ℝ) • ·) eq
  rw [smul_inv_smul₀ hp'.ne'] at he
  refine ⟨y, z, hy, ?_⟩
  rw [sub_eq_iff_eq_add.mp he]
  funext i
  simp [realGain]

/-- A marking row nonzero modulo `p` detects a gain in the small box. -/
theorem marked_lift (r p : ℕ) (hp : 0 < p) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), Wide (sites T W univ 1) K →
      ∀ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) →
        ∃ (x : Fin N → ℝ) (v : Fin r → ℤ), (∀ i, 0 ≤ x i ∧ x i ≤ τ) ∧
          realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain v ∧
          ¬ ((p : ℤ) ∣ a ⬝ᵥ v) := by
  obtain ⟨K, hK, hit⟩ := residue_hit r p hp τ hτ
  refine ⟨K, hK, ?_⟩
  rintro N h T W wide a ⟨i, hi⟩
  obtain ⟨y, z, hy, eq⟩ := hit _ (sites_finite T W univ 1)
    ⟨_, zero_site T W univ 1⟩ wide (Pi.single i 1)
  obtain ⟨x, _, bx, xt, xw⟩ := convex_lift hy
  refine ⟨τ • x, (p : ℤ) • z + Pi.single i 1, fun j ↦ ?_, ?_, ?_, ?_⟩
  · exact ⟨mul_nonneg hτ.le (bx j).1, mul_le_of_le_one_right hτ.le (bx j).2⟩
  · rw [mulVec_smul, xt, smul_zero]
  · rw [mulVec_smul, xw, eq]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
    dvd_add_right (dvd_mul_right _ _)]
  exact hi

end GroupOptimization.GeneralDeltaIP.Gain

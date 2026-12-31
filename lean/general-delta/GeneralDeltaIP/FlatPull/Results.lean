import GeneralDeltaIP.FlatSlice.Results

/-! # Lifting a lattice point from the projection of an integral slice -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Flat

/-- Reinserting the common first coordinate is affine, so the preimage
of the original hull contains the hull of the projected points. -/
theorem slice_pull {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {t : ℤ}
    {p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (hp : ∀ x ∈ S, p x ∈ convexHull ℝ S ∧ p x 0 = (t : ℝ)) {z : Fin n → ℤ}
    (hz : realGain z ∈ convexHull ℝ ((fun x ↦ p x ∘ Fin.succ) '' S)) :
    ∃ u : Fin (n+1) → ℤ, realGain u ∈ convexHull ℝ S := by
  let f : (Fin n → ℝ) → Fin (n+1) → ℝ := fun y ↦ Fin.cons (t : ℝ) y
  have sub : (fun x ↦ p x ∘ Fin.succ) '' S ⊆ f ⁻¹' convexHull ℝ S := by
    rintro _ ⟨x, hx, rfl⟩
    have eq : f (p x ∘ Fin.succ) = p x := by
      funext i
      cases i using Fin.cases with
      | zero => exact (hp x hx).2.symm
      | succ i => simp [f]
    rw [Set.mem_preimage, eq]
    exact (hp x hx).1
  have cv : Convex ℝ (f ⁻¹' convexHull ℝ S) := by
    intro x hx y hy a b ha hb hab
    have eq : f (a • x + b • y) = a • f x + b • f y := by
      funext i
      cases i using Fin.cases with
      | zero => simp [f, ← add_mul, hab]
      | succ i => simp [f]
    rw [Set.mem_preimage, eq]
    exact convex_convexHull ℝ S hx hy ha hb hab
  have eq : realGain (Fin.cons t z) = f (realGain z) := by
    funext i
    cases i using Fin.cases <;> simp [realGain, f]
  exact ⟨Fin.cons t z, eq.symm ▸ (show f (realGain z) ∈ convexHull ℝ S from
    convexHull_min sub cv hz)⟩

end GroupOptimization.GeneralDeltaIP.Gain.Flat

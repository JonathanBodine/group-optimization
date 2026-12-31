import GeneralDeltaIP.SiteConvexity.Sparse
import GeneralDeltaIP.SiteConvexity.Vertex

/-! # Interpolation of midpoint-convex integer site prices -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

namespace Site

/-- On a fixed family, twice the cardinality suffices for the scale. -/
theorem small_family {r m : ℕ} {ι : Type} [Fintype ι] (F : (Fin r → ℤ) → ℤ)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (v : ι → Fin r → ℤ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (hz : ∀ j, ∑ i, a i * (v i j : ℝ) = 0)
    (hp : 0 < m) (hc : 2 * Fintype.card ι ≤ m) :
    (F 0 : ℝ) ≤ ∑ i, a i * (F ((m : ℤ) • v i) : ℝ) := by
  let w := fun i => (m : ℝ) * a i
  have hw : Feasible m v 0 w := by
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) (ha i), ?_, ?_⟩
    · simp [w, ← Finset.mul_sum, hs]
    · intro j
      simp [w, mul_assoc, ← Finset.mul_sum, hz]
  obtain ⟨z, u, h⟩ := exists_optimal F hw
  have hle := (h.2 _ _ hw).1.trans (h.gap_nonpos hm hp hc)
  have hpos : (0 : ℝ) < m := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ hpos
  simpa only [gap, w, mul_assoc, ← Finset.mul_sum] using sub_nonpos.mp hle

end Site

theorem siteConvexity : SiteConvexity := by
  intro r F hm ι _ v a ha hs hz
  let m := 4 * (r+1)
  let price := fun i => (F ((m : ℤ) • v i) : ℝ)
  obtain ⟨κ, hκ, f, b, hc, hb, hsum, he, hp⟩ := Site.sparse v price a ha hs
  change (F 0 : ℝ) ≤ ∑ i, a i * price i
  rw [← hp]
  exact Site.small_family (m := m) F hm (v ∘ f) b hb hsum
    (fun j => (he j).trans (hz j)) (by unfold m; omega) (by unfold m; omega)

end GroupOptimization.GeneralDeltaIP.Gain

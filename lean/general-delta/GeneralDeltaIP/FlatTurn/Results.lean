import GeneralDeltaChallenges.GainHull
import GeneralDeltaIP.FlatBasis.Results

/-!
# Turning a primitive direction into the first coordinate

Right multiplication by the basis matrix takes nonzero integral
functionals to nonzero integral functionals. The integral inverse
transports points of the transformed hull back to the original hull.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Flat

open Matrix

variable {r : ℕ} {U V : Matrix (Fin r) (Fin r) ℤ} {S : Set (Fin r → ℝ)} {D : ℝ}

private theorem wide_turn (uv : U * V = 1) (wide : Wide S D) :
    Wide ((fun x ↦ realMatrix U *ᵥ x) '' S) D := by
  intro c hc
  have nz : c ᵥ* U ≠ 0 := by
    intro e
    apply hc
    have h := congrArg (· ᵥ* V) e
    rwa [vecMul_vecMul, uv, vecMul_one, zero_vecMul] at h
  obtain ⟨x, hx, y, hy, h⟩ := wide _ nz
  refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
  have cast : realGain (c ᵥ* U) = realGain c ᵥ* realMatrix U :=
    funext fun i ↦ (Int.castRingHom ℝ).map_vecMul U c i
  dsimp only
  rw [← mulVec_sub, dotProduct_mulVec, ← cast]
  exact h

private theorem hull_turn (vu : V * U = 1) {z : Fin r → ℤ}
    (hz : realGain z ∈ convexHull ℝ ((fun x ↦ realMatrix U *ᵥ x) '' S)) :
    realGain (V *ᵥ z) ∈ convexHull ℝ S := by
  have cast : realGain (V *ᵥ z) = realMatrix V *ᵥ realGain z :=
    funext fun i ↦ (Int.castRingHom ℝ).map_mulVec V z i
  rw [cast]
  have sub : (fun x ↦ realMatrix U *ᵥ x) '' S ⊆
      (realMatrix V).mulVecLin ⁻¹' convexHull ℝ S := by
    rintro _ ⟨x, hx, rfl⟩
    change realMatrix V *ᵥ (realMatrix U *ᵥ x) ∈ convexHull ℝ S
    have inv : realMatrix V * realMatrix U = 1 := by
      rw [realMatrix, realMatrix, ← Matrix.map_mul, vu]
      simp
    rw [mulVec_mulVec, inv, one_mulVec]
    exact subset_convexHull ℝ S hx
  exact convexHull_min sub ((convex_convexHull ℝ S).linear_preimage _) hz

/-- Use the prescribed primitive direction as the first coordinate. -/
theorem turn {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {D : ℝ} {a b : Fin (n+1) → ℤ}
    (prim : b ⬝ᵥ a = 1) (wide : Wide S D)
    (short : ∀ x ∈ S, ∀ y ∈ S, realGain a ⬝ᵥ (x - y) ≤ (3/2 : ℝ) * D) :
    ∃ R : Set (Fin (n+1) → ℝ), (S.Finite → R.Finite) ∧ Wide R D ∧
      (∀ x ∈ R, ∀ y ∈ R, x 0 - y 0 ≤ (3/2 : ℝ) * D) ∧
      ((∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ R) →
        ∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ S) := by
  obtain ⟨U, V, uv, vu, rfl⟩ := primitive_matrix a b prim
  refine ⟨_, fun fin ↦ fin.image _, wide_turn uv wide, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := short x hx y hy
    rw [dotProduct_sub] at h
    exact h
  · rintro ⟨z, hz⟩
    exact ⟨V *ᵥ z, hull_turn vu hz⟩

end GroupOptimization.GeneralDeltaIP.Gain.Flat

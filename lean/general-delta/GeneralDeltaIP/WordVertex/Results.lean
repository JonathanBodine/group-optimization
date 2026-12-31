import GeneralDeltaIP.WordVertex.Face
import GeneralDeltaIP.BasicBox.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases
import GroupOptimization.TU.Basic

/-! # Rounding a kernel point of a TU matrix to a binary word -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

/-- Full row rank supplies the pivot, while TU bounds every minor by one. -/
theorem MaxMinors.of_tu (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) : MaxMinors T 1 := by
  constructor
  · obtain ⟨I, hi⟩ :=
      (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ T)ᵀ).mp full
    rw [← transpose_submatrix, det_transpose] at hi
    change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0 at hi
    rw [← Int.cast_det] at hi
    exact ⟨I, by exact_mod_cast hi⟩
  · intro I
    obtain ⟨s, he⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin h) id I
    rw [← he]
    cases s <;> decide

/-- Round inside the face determined by the original endpoints. The
vertex denominator divides 1!, so every coordinate is zero or one. -/
theorem tu_word (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x c : Fin N → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      c ⬝ᵥ x ≤ c ⬝ᵥ realGain y ∧ (∀ i, (x i = 0 → y i = 0) ∧ (x i = 1 → y i = 1)) := by
  obtain ⟨z, bz, hz, hc, he, ind⟩ := WordVertex.face c box ht
  have ints : ∀ i, ∃ t : ℤ, z i = t := by
    simpa using vertex_denominators (.of_tu tu full) z 0 bz
      (by rw [hz]; ext; simp) ind
  choose y hy using ints
  have eq : z = realGain y := funext hy
  refine ⟨y, ?_, ?_, by rwa [← eq], ?_⟩
  · intro i
    have b := bz i
    rw [hy i] at b
    have : 0 ≤ y i ∧ y i ≤ 1 := by exact_mod_cast b
    omega
  · have cast : realMatrix T *ᵥ realGain y = realGain (T *ᵥ y) :=
      funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T y i).symm
    rw [eq, cast] at hz
    simpa [realGain, funext_iff] using hz
  · intro i
    constructor <;> intro hi <;>
      have e := (hy i).symm.trans ((he i (by simp [hi])).trans hi) <;>
      exact_mod_cast e

end GroupOptimization.GeneralDeltaIP.Gain

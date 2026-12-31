import GeneralDeltaIP.BasicLift.Results
import GeneralDeltaIP.BoxVertex.Results
import GeneralDeltaIP.SmallDeletion.Results

/-! # Clearing denominators at a vertex of the unit box

Fixed coordinates are zero or one. Subtracting their contribution
leaves an integral right side supported by the free columns. Their
independence identifies the supported lift with the scaled free part.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

theorem vertex_denominators {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ} (h : MaxMinors A d) (y : Fin N → ℝ) (b : J → ℤ)
    (box : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (he : realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On (free y) w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t := by
  classical
  let z : Fin N → ℤ := fun i ↦ if y i = 1 then 1 else 0
  let u : Fin N → ℝ := fun i ↦ z i
  have hs : On (free y) (y - u) := by
    intro i hi
    by_cases e : y i = 1
    · simp [u, z, e]
    have hz : y i = 0 := by
      by_contra hn
      exact hi (mem_free.mpr ⟨lt_of_le_of_ne (box i).1 (Ne.symm hn),
        lt_of_le_of_ne (box i).2 e⟩)
    simp [u, z, hz]
  have hu : realMatrix A *ᵥ u = (fun j ↦ ((A *ᵥ z) j : ℝ)) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
  have hr : realMatrix A *ᵥ (y - u) = (fun j ↦ ((b - A *ᵥ z) j : ℝ)) := by
    rw [mulVec_sub, he, hu]
    ext j
    simp
  intro i
  obtain ⟨t, ht⟩ := lift_independent h _ _ _ hs hr ind i
  refine ⟨t + (d.factorial : ℤ) * z i, ?_⟩
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ← ht, Pi.sub_apply, mul_sub, sub_add_cancel]

theorem basicBox : BasicBox := by
  intro J inst dec N d A h F S x b hx box he
  obtain ⟨y, hy, hybox, eq, le, ind⟩ := vertex A F S x hx box
  exact ⟨y, hy, hybox, eq.trans he, le, vertex_denominators h y b hybox (eq.trans he) ind⟩

theorem smallDeletion : SmallDeletion := smallDeletion_of_box basicBox

end GroupOptimization.GeneralDeltaIP.Gain

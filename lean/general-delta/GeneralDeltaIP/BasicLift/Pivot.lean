import GeneralDeltaChallenges.LiftBox
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # A full pivot using as many supported columns as possible

Replacing a pivot column outside the prescribed support by any
supported column must give a singular matrix. By Cramer's rule
the corresponding rows of the adjugate product vanish on the support.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.BasicLift

open Matrix Finset

variable {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ}

private theorem replacement (I : J → Fin N) (i : J) (j : Fin N) :
    ((A.submatrix id I).adjugate * A) i j =
      (A.submatrix id (Function.update I i j)).det := by
  let D := A.submatrix id I
  have he : D.updateCol i (A.col j) = A.submatrix id (Function.update I i j) := by
    ext a b
    simp only [updateCol_apply,D,submatrix_apply,Function.update_apply,id_eq,col_apply]
    split <;> rfl
  change (D.adjugate *ᵥ A.col j) i = _
  rw [← cramer_eq_adjugate_mulVec,cramer_apply,he]

theorem pivot (h : MaxMinors A d) (F : Finset (Fin N)) :
    ∃ I : J → Fin N, (A.submatrix id I).det ≠ 0 ∧
      ∀ i, I i ∉ F → ∀ j ∈ F, ((A.submatrix id I).adjugate * A) i j = 0 := by
  classical
  let B := univ.filter fun I : J → Fin N ↦ (A.submatrix id I).det ≠ 0
  let inside := fun I : J → Fin N ↦ univ.filter fun i ↦ I i ∈ F
  obtain ⟨I₀,h₀⟩ := h.pivot
  have hB : B.Nonempty := ⟨I₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨I,hI,best⟩ := exists_max_image B (fun I ↦ (inside I).card) hB
  refine ⟨I,(mem_filter.mp hI).2,?_⟩
  intro i hi j hj
  rw [replacement]
  by_contra hdet
  let K := Function.update I i j
  have hk : K ∈ B := mem_filter.mpr ⟨mem_univ _,hdet⟩
  apply (not_lt_of_ge (best K hk))
  apply card_lt_card
  constructor
  · intro a ha
    have hf := (mem_filter.mp ha).2
    have hai : a ≠ i := by rintro rfl; exact hi hf
    exact mem_filter.mpr ⟨mem_univ _,by simpa [K,hai] using hf⟩
  · intro sub
    have hmem : i ∈ inside K := by simp [inside,K,hj]
    exact hi (mem_filter.mp (sub hmem)).2

end GroupOptimization.GeneralDeltaIP.Gain.BasicLift

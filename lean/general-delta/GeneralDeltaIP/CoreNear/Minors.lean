import GeneralDeltaChallenges.SignedCore
import GeneralDeltaIP.ExtendRows.Results
import GeneralDeltaIP.SignedFactor.Results

/-! # A signed pivot inherits the determinant bound of the whole input -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Finset Matrix Module Cap
open scoped Classical

theorem simple_clean {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    Simple (clean A i) := by
  by_cases h : Simple (A i)
  · rwa [show clean A i = A i from funext fun j ↦ by simp [clean,h]]
  exact Or.inl (by funext j; simp [clean,h])

theorem inherited : Inherited := by
  intro D p I hi f s
  by_cases h : ∀ i, Simple (I.A (f i))
  · have eq : (clean I.A).submatrix f s = I.A.submatrix f s := by
      ext i j
      simp [clean,h i]
    rw [eq]
    by_cases hz : (I.A.submatrix f s).det = 0
    · simp [hz]
    obtain ⟨V,fac⟩ := signedFactor (I.A.submatrix f id) h s hz
    exact extendRows I hi f s V fac
  push Not at h
  obtain ⟨i,bad⟩ := h
  have zero : ((clean I.A).submatrix f s).det = 0 :=
    det_eq_zero_of_row_eq_zero i (by intro j; simp [clean,bad])
  simp [zero]

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

import GeneralDeltaIP.GroundTest.Results

/-! # The extra columns form a triangular system on the internal vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open Finset Matrix Module Cap
open scoped Classical

variable {N n m : ℕ} {π : Fin N → Fin n} {A : Matrix (Fin n) (Fin m) ℤ}

theorem links_zero (x : Fin (m + (bridges π).card) → ZMod 2)
    (h : (expand π A).map (Int.castRingHom (ZMod 2)) *ᵥ x = 0)
    (left : ∀ i : Fin m, x (i.castAdd (bridges π).card) = 0) : x = 0 := by
  have right (j : Fin (bridges π).card) : x (j.natAdd m) = 0 := by
    induction j using WellFounded.induction
      (InvImage.wf (slot π) (inferInstance : WellFoundedLT (Fin N))) with
    | h j ih =>
      have eq := congrFun h (slot π j)
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,Matrix.map_apply,
        Int.coe_castRingHom,expand,Matrix.of_apply,Fin.append_left,Fin.append_right,
        left,mul_zero,sum_const_zero,zero_add,Pi.zero_apply] at eq
      rw [sum_eq_single j] at eq
      · simpa [link] using eq
      · intro i _ ne
        have different : slot π j ≠ slot π i :=
          fun eq ↦ ne (((bridges π).orderEmbOfFin rfl).injective eq.symm)
        by_cases step : next π (slot π i) (slot π j)
        · rw [ih i step.2.1,mul_zero]
        simp [link,different,step]
      simp
  funext i
  cases i using Fin.addCases
  · exact left _
  exact right _

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

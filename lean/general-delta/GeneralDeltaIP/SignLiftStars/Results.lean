import GeneralDeltaChallenges.SignLift

/-! # Combining lifts of the vertex stars -/

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Finset Subdivision
open scoped Classical

theorem stars : Stars := by
  intro E V _ a z L lift
  choose R mem entry using fun v : V ↦
    lift (diff (ZMod 2) a z (Pi.single v 1)) ⟨_,rfl⟩
  let W : (V → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun u ↦ ∑ v, u v • R v
      map_add' := by intro u t; simp [add_smul,sum_add_distrib]
      map_smul' := by intro c u; simp [smul_sum,mul_smul] }
  have eval (u : V → ℚ) (e : E) : W u e = ∑ v, u v * R v e := by
    change (∑ v, u v • R v) e = _
    simp
  refine ⟨W,?_,?_⟩
  · intro e
    have test (v) := entry v e
    change ∀ v, if (Pi.single v 1 : V → ZMod 2) (z e) - (Pi.single v 1 : V → ZMod 2) (a e) = 0
      then R v e = 0 else R v e = 1 ∨ R v e = -1 at test
    by_cases eq : z e = a e
    · have zero (v) : R v e = 0 := by simpa [eq] using test v
      exact ⟨1,1,Or.inl rfl,Or.inl rfl,fun u ↦ by simp [eval,zero,eq]⟩
    have right : R (z e) e = 1 ∨ R (z e) e = -1 := by
      simpa [Ne.symm eq] using test (z e)
    have left : R (a e) e = 1 ∨ R (a e) e = -1 := by
      simpa [eq] using test (a e)
    refine ⟨R (z e) e,-R (a e) e,right,?_,?_⟩
    · rcases left with pos|neg
      · exact Or.inr (congrArg Neg.neg pos)
      exact Or.inl (by rw [neg,neg_neg])
    intro u
    rw [eval,← sum_subset (subset_univ ({z e,a e} : Finset V)) ?_,sum_pair eq]
    · ring
    intro v _ out
    simp only [mem_insert,mem_singleton,not_or] at out
    have zero : R v e = 0 := by simpa [Ne.symm out.1,Ne.symm out.2] using test v
    rw [zero,mul_zero]
  rintro _ ⟨u,rfl⟩
  exact L.sum_mem fun v _ ↦ L.smul_mem (u v) (mem v)

end GroupOptimization.GeneralDeltaIP.SignLift

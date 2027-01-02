import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem extraction_aux_add (a : InputForm) : a + a = 0 :=
  LinearMap.ext fun _ ↦ CharTwo.add_self_eq_zero _

theorem extraction_aux_four {a b : InputForm} (ha : a ≠ 0) (hb : b ≠ 0)
    (ne : a ≠ b) (j : InputForm) : j = 0 ∨ j = a ∨ j = b ∨ j = a + b := by
  let _ : Fintype InputForm := Fintype.ofInjective
    (fun g : InputForm ↦ (g : Input → ZMod 2)) DFunLike.coe_injective
  have nz : a + b ≠ 0 := fun h ↦ ne (add_right_cancel
    (h.trans (extraction_aux_add b).symm))
  have eq : ({0, a, b, a + b} : Finset InputForm) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2),
      Module.finrank_linearMap, Module.finrank_self, mul_one, ZMod.card]
    simp [Input, ha.symm, hb.symm, nz.symm, ne, ha, hb]
  simpa using (show j ∈ ({0, a, b, a + b} : Finset InputForm) by rw [eq]; simp)

end GroupOptimization.DeltaModularIP.Reduction
end

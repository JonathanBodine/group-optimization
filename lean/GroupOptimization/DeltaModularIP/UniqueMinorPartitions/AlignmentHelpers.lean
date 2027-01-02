import GroupOptimization.DeltaModularIP.Defs

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical

theorem alignment_aux_constant {α : Type} (f : ℤ → α)
    (step : ∀ i, f (i+1) = f i) (i : ℤ) : f i = f 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (step n).trans ih
  | pred n ih => exact (step (-(n:ℤ)-1)).symm.trans (by simpa using ih)

end GroupOptimization.DeltaModularIP
end

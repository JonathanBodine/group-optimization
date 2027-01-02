import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Set

/-! # A proper minor on a failed three-connectivity test -/

namespace GroupOptimization.DeltaModularIP.Shared.Three

variable {ι : Type}
variable [Fintype ι]

theorem labels (S : Set ι) : Nat.card S + Nat.card ↥(Sᶜ : Set ι) = Nat.card ι := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl S)

end GroupOptimization.DeltaModularIP.Shared.Three

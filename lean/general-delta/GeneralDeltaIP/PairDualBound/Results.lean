import GeneralDeltaIP.PairDualSelf.Results
import GeneralDeltaIP.PairDualCount.Results
import GeneralDeltaIP.PairDualBits.Results
import GeneralDeltaIP.PairDualRows.Results
import GeneralDeltaIP.PairDualOrth.Results

/-! # Few reading differences give few terminal discrepancies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem dualDefects : DualDefects := defectsOf selfDual dualCount

theorem discrepancyBound : Discrepancies := by
  intro n S T _ P M pathP
  obtain ⟨inj,add,perp⟩ := orthogonal P
  have le := dualDefects (opposite M) (against P) (fun y ↦ ends P y 0) inj add perp
  let A := fun i ↦ complementary P i + complementary P ((opposite M).mate i)
  have eq : delta (opposite M) ∘ against P = fun x i ↦ A i ⬝ᵥ x := by
    funext x i
    dsimp only [A]
    rw [add_dotProduct]
    rfl
  rw [eq] at le
  exact (le.trans (dotCount A)).trans (Nat.pow_le_pow_right (by decide) (rows P M pathP))

end GroupOptimization.GeneralDeltaIP.PairDual

import GeneralDeltaChallenges.MatesTransport
import GeneralDeltaIP.MatesBalance.Results

/-! # Restricting to the kept values and testing for zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem restrictValues : RestrictValues := by
  intro S T n m d M N D E g h skip v t z join ok
  have res (i) : residual D (v ∘ g) t z i = residual E v t z (g i) := by
    unfold residual
    rw [show D.shift i = E.shift (g i) from congrArg Prod.fst (h.same i)]
    rfl
  refine ⟨?_, (conserved h skip v t z join).symm.trans ok.2⟩
  intro i
  rw [res,res,h.paired]
  exact ok.1 _

theorem vanish : Vanish := by
  intro S T n m d M N D E g h v t join zero ok blank
  have nil := (anchors h.toAligned).2 v join zero
  funext i
  by_cases hi : primary N i
  · exact nil i hi
  have pair := ok.1 i
  simp only [residual,blank,add_zero] at pair
  exact pair.symm.trans (nil _ (((firstSide N).1 i).mpr hi))

end GroupOptimization.GeneralDeltaIP.Mates

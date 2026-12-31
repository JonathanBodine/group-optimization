import GeneralDeltaIP.CapRecursion.Choice
import GeneralDeltaIP.CutPrice.Results
import GeneralDeltaIP.CenterPrice.Results
import GeneralDeltaIP.RegularBase.Results
import GeneralDeltaIP.Main

/-! # Recursion using cap halving and a replaceable remaining case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

theorem byCap (dec : Decomposition) (D : ℕ) (pos : 0 < D) :
    ∀ a, BasePricing (closeDisplay a) D := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro a g
    by_cases small : D ≤ 1
    · exact weaken (fun _ _ _ cap _ ↦ ⟨cap,cap.trans small⟩) (regularBase D g)
    obtain ⟨k,P,makeCase,priceCase⟩ := dec D a (by omega)
    have next := ih (D / 2) (by omega) (by omega) (a + Nat.log 2 D) g
    exact convertPricing _ _ D g makeCase
      (choicePrice _ _ D g (halve D g a k pos next) (priceCase g))

theorem recurse : Recurse := fun h D g pos _ a ↦ centerPrice D g a (byCap h D pos a g)

theorem regime : Regime := by
  intro P D C g k pos le finder
  exact convertPricing _ _ _ _ finder (useNearby _ _ _ _ _ le
    (regularSigned C g k (pos.trans_le le)))

theorem combine : Combine := fun boundHyp h ↦
  (assembly boundHyp (recurse h).remaining).1

end GroupOptimization.GeneralDeltaIP.Gain.Cut

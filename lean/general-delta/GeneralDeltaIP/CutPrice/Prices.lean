import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.OverSpace.Results
import GeneralDeltaIP.PairPricing.Results

/-! # Pricing the two projections with one group bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {C D g a k : ℕ}

theorem overPrice {E : Encoding} (pos : 0 < C) (le : D ≤ C)
    (h : BasePricingAt E C g) : BasePricingAt (nearby true E C k) D g := by
  obtain ⟨q,d,e,run⟩ := overTransfer E C C g k pos le_rfl h
  refine Base.useBlock le ⟨q,d,e,fun F z ok incl ↦ run F z ?_ (incl rfl)⟩
  exact ⟨ok.full,ok.cap,ok.order,ok.basis,ok.small,ok.near,ok.small,ok.display⟩

theorem pairPrice (h : BasePricingAt (closeDisplay a) C g) :
    BasePricingAt (pair C a) (bound D C) g := by
  have part : BasePricingAt (limited C (closeDisplay a)) (bound D C) g :=
    weaken (fun _ _ _ _ hp ↦ hp) h
  have big := pairPricing _ _ _ _ part part
  refine weaken (fun n X z cap hz ↦ ⟨cap,?_⟩) big
  obtain ⟨A,eq,space,ok⟩ := hz
  have le : C ≤ bound D C := by
    unfold bound
    by_cases zero : C = 0
    · simp [zero]
    exact (Nat.le_mul_of_pos_right C (Nat.pos_of_ne_zero zero)).trans (le_max_right _ _)
  exact ⟨A,eq,space,ok.support,⟨ok.left.full,ok.left.cap.trans le,ok.left.display⟩,
    ⟨ok.right.full,ok.right.cap.trans le,ok.right.display⟩⟩

theorem priceFromMake (mk : Make) : Price := by
  intro D C g a k hd h
  have le : D ≤ bound D C := le_max_left _ _
  exact convertPricing _ _ D g (mk D C a k) (overPrice (hd.trans_le le) le (pairPrice h))

end GroupOptimization.GeneralDeltaIP.Gain.Cut

import GeneralDeltaIP.WingSwitch.Count
import GeneralDeltaIP.WingBudget.Results
import GeneralDeltaIP.ExportPin.Results
import GeneralDeltaIP.SwitchPieces.Results
import GeneralDeltaIP.OrderedBalance.Results
import GeneralDeltaIP.WingParts.Basic

/-! # From a physical feedback bound to regularity after zero pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem wingReduction : WingReduction := by
  intro pieces s c
  obtain ⟨k,hk⟩ := budgetReduction pieces s c
  refine ⟨18*c*(c+k),?_⟩
  intro N h r I _ M P D pack one bot lim
  obtain ⟨x,hx,detect⟩ := witnessWord M P D one
  obtain ⟨η,signs,bound⟩ := hk M P D pack one bot lim x hx
  refine ⟨η,signs,?_⟩
  intro y word
  have read : P *ᵥ y = ∑ i, D.value i y := by
    simp only [Wings.value,← mulVec_sum,portion_sum]
  rw [read,dotProduct_sum]
  push_cast
  calc
    _ ≤ ∑ i, 18 * (c : ℤ) * D.charge x η i :=
      sum_le_sum fun i _ ↦ D.charge_price x η one bot lim signs i (detect i η signs) y word
    _ = 18 * (c : ℤ) * ∑ i, D.charge x η i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (D.sum_charge x η one lim bound) (by positivity)

theorem pinWings : PinWings := by
  intro feedback s c
  obtain ⟨K,hK⟩ := wingReduction (switchReduction (feedbackReduction feedback)) s c
  refine ⟨2*K,?_⟩
  intro N h r I _ M P D pack one bot lim
  obtain ⟨η,signs,bound⟩ := hK M P D pack one bot lim
  exact exportPin M P K D.tu D.small one bot η signs (fun x box ker ↦ bound x ⟨box,ker⟩)

end GroupOptimization.GeneralDeltaIP.Flow

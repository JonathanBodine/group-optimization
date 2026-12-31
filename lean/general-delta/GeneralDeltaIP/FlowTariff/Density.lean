import GeneralDeltaIP.FlowTariff.Band

/-! # The minimum price per flipped edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {z : I → ℤ}

omit [LinearOrder V] in
theorem total_lhs (f : I → Dart V) (x : Col V I → ℤ) (z : I → ℤ) :
    z ⬝ᵥ lhs f x = rate x * gain z + price x ⬝ᵥ flux f z + ∑ i, charge x i ⬝ᵥ z := by
  rw [dot_flux,gain,mul_sum]
  simp_rw [dotProduct_comm (charge x _)]
  unfold lhs
  simp_rw [dotProduct_comm (Values f _)]
  unfold dotProduct
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  rw [add_assoc]
  congr 1
  · exact sum_congr rfl fun i _ ↦ mul_comm _ _
  congr 1
  rw [sum_comm]

theorem total_bound (hc : Control f x) (hz : Feasible f z) :
    rate x * gain z ≤ z ⬝ᵥ lhs f x := by
  rw [total_lhs,hz.flow,dotProduct_zero,add_zero]
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro i _
  exact le_trans (sum_nonneg fun a ha ↦ sub_nonneg.mpr (hz.cut _ _ (cut_cross hc ha)))
    (bill_lower hc hz.nonneg i)

theorem dual_bound (H : (model f c trial).Cert Z) (h : Feasible f z) :
    rate Z.x * gain z ≤ (Z.p:ℤ) * (c ⬝ᵥ z) := by
  obtain ⟨_,ctl,main⟩ := (primal_iff _).mp H.primal
  refine (total_bound ctl h).trans ?_
  rw [dotProduct_comm z]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (main i) (h.nonneg i)

theorem optimalDensity : OptimalDensity := by
  intro V I _ _ _ f c Z H
  have feas := usage_ok H
  have bound := usage_bound H
  have sign := ((primal_iff _).mp H.primal).1.1
  have tight := H.tight
  rw [obj_int,rhs,ite_eq_left rfl] at tight
  have eq : (Z.p:ℤ) * (c ⬝ᵥ usage Z.y) = rate Z.x * gain (usage Z.y) := by
    refine le_antisymm ?_ (dual_bound H feas)
    rw [← tight,mul_comm]
    exact mul_le_mul_of_nonpos_left bound sign
  refine ⟨by exact_mod_cast H.pos,sign,fun y b h ↦ dual_bound H (binaryValid f y b h),feas,eq,?_⟩
  intro neg
  have eq' := mul_right_cancel₀ neg.ne (show (Z.q:ℤ) * rate Z.x = gain (usage Z.y) * rate Z.x by
    rw [tight,eq,mul_comm])
  rw [← eq']
  exact_mod_cast H.denom

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

import GeneralDeltaIP.FlowSeries.Portions

/-! # Simultaneous sublist witnesses for the global change -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem steps (h : J.Ready r) (y : J.Word) :
    ∃ (I : Type) (D : J.Series I) (U : Finset I),
      D.Offered ∧ D.Conformal y ∧ D.Reaches U y ∧
      cost J.T y - cost J.T J.x = ∑ l ∈ U, D.pay l := by
  choose d v a p info using fun i ↦ h.valid.exchange i (J.x i) (y i)
  let D : J.Series (Σ i, Fin (d i)) :=
    ⟨Sigma.fst,fun l ↦ v l.1 l.2,fun l ↦ a l.1 l.2,fun l ↦ p l.1 l.2⟩
  have all_cost : cost J.T y - cost J.T J.x = ∑ l, D.pay l := by
    rw [Fintype.sum_sigma,cost,cost,← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ (info i).2.2.1.symm
  refine ⟨_,D,univ,?_,fun l ↦ (info l.1).2.2.2.1 l.2,⟨?_,?_,all_cost.le⟩,all_cost⟩
  · intro S
    let U (i) := univ.filter (fun j ↦ (⟨i,j⟩ : Σ k, Fin (d k)) ∈ S)
    choose w res using fun i ↦ (info i).2.2.2.2 (U i)
    choose z key using fun i ↦ (res i).1
    refine ⟨z,fun i ↦ ?_,?_,?_⟩
    · change J.move i (z i) = portion Sigma.fst D.step S i
      rw [portion_sigma,move,(key i).1,add_sub_cancel_left]
    · intro i
      change (J.T i).h (z i) - (J.T i).h (J.x i) = portion Sigma.fst D.gain S i
      rw [portion_sigma,(key i).2.1,add_sub_cancel_left]
    rw [← total_portions D.slot D.pay S,cost,cost,← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    change _ ≤ portion Sigma.fst D.pay S i
    rw [portion_sigma,(key i).2.2]
    exact sub_le_iff_le_add'.mpr (res i).2
  · intro i
    change J.move i (y i) = portion Sigma.fst D.step univ i
    rw [portion_sigma]
    simp only [mem_univ,filter_true]
    exact (info i).1.symm
  intro i
  change J.shift i (y i) = portion Sigma.fst D.gain univ i
  rw [portion_sigma]
  simp only [mem_univ,filter_true]
  exact (info i).2.1.symm

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

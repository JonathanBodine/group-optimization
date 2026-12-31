import GeneralDeltaIP.FlowRepair.Reserve

/-! # Filling the residual gain on reserved tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

variable [Fintype G] (P : J.Reserve t)

theorem Reserve.rare {H : AddSubgroup G} (incl : P.H ≤ H) :
    (J.rare H t).card ≤ Fintype.card G ^ 2 := by
  refine le_trans (card_le_card ?_) P.bound
  intro i hi
  obtain ⟨j,mv,no,co⟩ := (mem_filter.mp hi).2
  by_contra absent
  exact no (incl (P.outside i absent _ ⟨j,mv,rfl,by rw [reduced_base mv]; exact co⟩))

def goal (J : Instance G) := J.a - mark J.T J.x

theorem Reserve.forbid {y w : J.Word} (h : J.Ready r) (opt : J.optimal y) (pos : 0 < t)
    (big : (Fintype.card G + 1 : ℚ) * t < J.excess y)
    (free : ∀ i ∈ P.S, w i = J.x i)
    (bal : J.effect w = 0)
    (gain : QuotientAddGroup.mk' P.H (J.net w) = QuotientAddGroup.mk' P.H J.goal)
    (small : (J.expense w : ℚ) ≤ t) : False := by
  have rem : J.goal - J.net w ∈ P.H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' P.H _ = 0
    rw [map_sub,gain,sub_self]
  obtain ⟨A,x,sub,size,bounds,sum⟩ := P.fill _ rem
  let z : J.Word := fun i ↦ if i ∈ A then x i else w i
  have sz {K : Type} [AddCommGroup K] (f : ∀ i, Fin (J.T i).size → K)
      (hf : ∀ i, f i (J.x i) = 0) :
      ∑ i, f i (z i) = (∑ i, f i (w i)) + ∑ i ∈ A, f i (x i) := by
    have conv : ∑ i ∈ A, f i (x i) = ∑ i, if i ∈ A then f i (x i) else 0 := by
      rw [← sum_filter]
      simp
    rw [conv,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [z,hi,free i (sub hi),hf]
    simp [z,hi]
  have eff : J.effect z = 0 := by
    rw [effect,sz J.contrib J.contrib_self,← effect,bal,zero_add]
    exact sum_eq_zero fun i hi ↦ by rw [contrib,(bounds i hi).1,emit_zero]
  have feas : J.feasible z := by
    refine ⟨sub_eq_zero.mp ((effect_eq z).symm.trans eff),?_⟩
    have eq : J.net z = J.goal := by
      rw [net,sz J.shift J.shift_self,← net,sum,add_sub_cancel]
    exact sub_left_injective ((net_eq z).symm.trans eq)
  have le : J.excess y ≤ J.expense z := by
    rw [expense_eq eff]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (opt.2 z feas) _) h.quoted.pos.le
  have cost : (∑ i ∈ A, (J.reduced i (x i) : ℚ)) ≤ Fintype.card G * t := by
    calc
      _ ≤ ∑ _i ∈ A, t := sum_le_sum fun i hi ↦ (bounds i hi).2
      _ = (A.card : ℚ) * t := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) pos.le
  rw [expense,sz J.reduced J.reduced_self,← expense] at le
  have le' := (Int.cast_le (R := ℚ)).mpr le
  push_cast at le'
  linarith

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

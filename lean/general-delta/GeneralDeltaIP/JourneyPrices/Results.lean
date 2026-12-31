import GeneralDeltaChallenges.JourneyPrices
import GeneralDeltaIP.Assignment.Tight

/-! # Assignment potentials and pointwise cheaper permutations -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open GroupOptimization.GeneralDeltaIP.Flow Finset Function

private theorem bijOnAll {V : Type} [Fintype V] {σ : V → V} :
    Set.BijOn σ (univ : Finset V) (univ : Finset V) ↔ Bijective σ := by
  rw [coe_univ,Set.bijOn_univ]

theorem price : Price := by
  rintro V _ D S T H ⟨τ,bij,ok⟩
  have cover : Covers (allowed D S T) univ :=
    ⟨τ,bijOnAll.mpr bij,fun x _ ↦ ok x⟩
  obtain ⟨r,s,good,best⟩ := Assignment.maximum cover (cost H T)
  obtain ⟨σ,perm,hit⟩ := Assignment.tight good best
  refine ⟨σ,s,fun x ↦ -r x,bijOnAll.mp perm,fun x ↦ (hit x (mem_univ x)).1,?_,?_⟩
  · intro x y edge
    rw [sub_neg_eq_add,add_comm]
    exact good x (mem_univ x) y (mem_univ y) edge
  intro x
  rw [sub_neg_eq_add,add_comm]
  exact (hit x (mem_univ x)).2

theorem keepPrice : KeepPrice := by
  intro V _ D S T H σ τ a b prices bij ok cheaper
  have le (x) (_ : x ∈ univ) : a (τ x) ≤ a (σ x) :=
    (sub_le_sub_iff_right (b x)).mp
      (((prices.bound x _ (ok x)).trans (cheaper x)).trans_eq (prices.tight x).symm)
  have equal := (sum_eq_sum_iff_of_le le).mp
    ((Assignment.perm_sum (bijOnAll.mpr bij) a).trans
      (Assignment.perm_sum (bijOnAll.mpr prices.bij) a).symm)
  refine ⟨bij,ok,prices.bound,?_⟩
  intro x
  refine le_antisymm (prices.bound x _ (ok x)) ?_
  rw [equal x (mem_univ x),prices.tight]
  exact cheaper x

end GroupOptimization.GeneralDeltaIP.Journey

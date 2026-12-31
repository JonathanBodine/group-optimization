import GeneralDeltaChallenges.SignalEnds

/-! # Cancellation of integrated offsets along an incidence path -/

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Border Timed

theorem integrateStep : Integrate := by
  intro n v
  constructor
  · simp [integrate]
  intro i
  unfold integrate
  rw [← sum_add_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ ne
  have same : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  simp only [same, CharTwo.add_self_eq_zero]

theorem incidence : Incidence := by
  intro n S T P pathP a i
  have ne : i.castSucc ≠ i.succ := (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  have pair : univ.filter (fun r ↦ r = i.castSucc ∨ r = i.succ) = {i.castSucc,i.succ} := by
    ext r
    simp
  unfold path at pathP
  simp only [evaluate, pathP, mul_ite, mul_one, mul_zero, ← sum_filter, pair]
  rw [sum_pair ne]

theorem values : Values := by
  intro n S T _ P pathP
  have read (x z a i) : value P (offset P) x z a i = a i.castSucc + a i.succ := by
    rw [value, incidence P pathP, Pi.add_apply, Pi.add_apply, add_add_add_comm
      (a i.castSucc), offset, (integrateStep _).2 i]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨read,?_⟩
  intro i j adj
  let e : Fin n := ⟨i.val,by omega⟩
  have left : e.castSucc = i := Fin.ext rfl
  have right : e.succ = j := Fin.ext adj
  refine ⟨e,?_⟩
  intro x z a
  rw [read, left, right]
  exact (by decide : ∀ u v : ZMod 2, u + v = 0 ↔ u = v) _ _

end GroupOptimization.GeneralDeltaIP.Signal

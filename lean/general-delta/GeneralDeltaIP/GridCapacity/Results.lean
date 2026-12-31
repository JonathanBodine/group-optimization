import GeneralDeltaIP.GridCapacity.Basic

/-! # The capacity of a subset of a linking set -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Module Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T J H : Set E}

namespace Capacity

theorem sub_ind (hj : rk U J = J.ncard) (sub : H ⊆ J) : rk U H = H.ncard := by
  have h := subadd U H (J \ H)
  rw [Set.union_sdiff_cancel sub] at h
  have a := card U H
  have b := card U (J \ H)
  have c := Set.ncard_inter_add_ncard_sdiff_eq_ncard J H
  rw [Set.inter_eq_right.mpr sub] at c
  omega

theorem sub_skew (hj : rk U J = J.ncard) (add : rk U (S ∪ J) = rk U S + J.ncard)
    (sub : H ⊆ J) : rk U (S ∪ H) = rk U S + H.ncard := by
  have hi := sub_ind hj sub
  have le := mono_left U S sub
  unfold overlap at le
  rw [Set.union_comm H S, Set.union_comm J S] at le
  have := subadd U S H
  omega

end Capacity

theorem LinkingSet.subset (h : LinkingSet U S T J) (sub : H ⊆ J) : LinkingSet U S T H :=
  ⟨h.off.mono_right sub, Capacity.sub_ind h.ind sub,
    Capacity.sub_skew h.ind h.left sub, Capacity.sub_skew h.ind h.right sub⟩

theorem LinkingSet.formula (h : LinkingSet U S T H) :
    capacity U S T H = overlap U S T + nullity (center U (S ∪ T)) H := by
  have a := Outside.pin_rank U H S
  have b := Outside.pin_rank U H T
  have c := Outside.pin_rank U H (S ∪ T)
  have d := Outside.pin_rank U (S ∪ T) H
  rw [Set.union_comm H] at d
  have := Capacity.subadd U S T
  have := Capacity.card (center U (S ∪ T)) H
  have := h.ind
  have := h.left
  have := h.right
  unfold capacity overlap nullity
  omega

theorem linkCapacity : LinkCapacity := by
  intro E _ U S T J _ h H sub
  have small := h.subset sub
  exact ⟨small,small.formula,connects_capacity U S T H⟩

end GroupOptimization.GeneralDeltaIP.Grid

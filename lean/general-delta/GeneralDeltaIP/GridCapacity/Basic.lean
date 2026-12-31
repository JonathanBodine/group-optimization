import GeneralDeltaChallenges.GridConnect
import GeneralDeltaIP.MarkOrder.Results
import GeneralDeltaIP.MarkLink.Step

/-! # Every pinned overlap is a lower bound for terminal connectivity -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T J : Set E} {k : ℕ}

namespace Capacity

theorem submod (U : Space E) (S T : Set E) :
    rk U (S ∪ T) + rk U (S ∩ T) ≤ rk U S + rk U T :=
  finrank_project_submodular U S T

theorem subadd (U : Space E) (S T : Set E) : rk U (S ∪ T) ≤ rk U S + rk U T :=
  (Nat.le_add_right ..).trans (submod U S T)

theorem card (U : Space E) (S : Set E) : rk U S ≤ S.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := ZMod 2)]
  exact Submodule.finrank_le _

theorem cut_pin (U : Space E) (J A : Set E) :
    cutOrder (center U J) A ≤ cutOrder U A := by
  have split := subadd U (A ∩ J) (Aᶜ ∩ J)
  rw [← Set.union_inter_distrib_right,Set.union_compl_self,Set.univ_inter] at split
  have left := submod U A J
  have right := submod U Aᶜ J
  have l := Outside.pin_rank U J A
  have r := Outside.pin_rank U J Aᶜ
  have total : rk U J + finrank (ZMod 2) (center U J) = finrank (ZMod 2) U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) J)
  have cut (V : Space E) : cutOrder V A + finrank (ZMod 2) V = rk V A + rk V Aᶜ :=
    cutOrder_add_finrank V A
  rw [← @Nat.add_le_add_iff_right _ _ (finrank (ZMod 2) U),cut U,← total,
    add_comm (rk U J),← add_assoc,cut (center U J)]
  omega

theorem mono_left (U : Space E) (T : Set E) {A : Set E} (sub : S ⊆ A) :
    overlap U S T ≤ overlap U A T := by
  have h := submod U (S ∪ T) A
  have le := Linking.mono U (show S ⊆ (S ∪ T) ∩ A from Set.subset_inter Set.subset_union_left sub)
  have eq : (S ∪ T) ∪ A = A ∪ T := by
    rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub]
  rw [eq] at h
  unfold overlap
  omega

theorem connects_overlap (U : Space E) (S T : Set E) : Connects U S T (overlap U S T) := by
  intro A sub dis
  have other : T ⊆ Aᶜ := fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht
  have h := mono_left U A other
  unfold overlap at h
  rw [Set.union_comm T A,Set.union_comm Aᶜ A,add_comm (rk U T),add_comm (rk U Aᶜ)] at h
  refine (mono_left U T sub).trans (h.trans ?_)
  have full : project U Set.univ = U.map (restrictCoords (ZMod 2) Set.univ) := rfl
  have dim : rk U Set.univ = finrank (ZMod 2) U := by
    have inj : Function.Injective (restrictCoords (ZMod 2) (Set.univ : Set E)) :=
      fun _ _ eq ↦ funext fun i ↦ congrFun eq ⟨i,Set.mem_univ _⟩
    rw [rk,full]
    exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm
  rw [Set.union_compl_self,dim]
  exact le_rfl

end Capacity

theorem Connects.unpin (h : Connects (center U J) S T k) : Connects U S T k :=
  fun A sub dis ↦ (h A sub dis).trans (Capacity.cut_pin U J A)

theorem connects_capacity (U : Space E) (S T J : Set E) :
    Connects U S T (capacity U S T J) :=
  (Capacity.connects_overlap (center U J) S T).unpin

end GroupOptimization.GeneralDeltaIP.Grid

import GeneralDeltaChallenges.SmallSets
import GroupOptimization.Graphic.Grid

/-! # Size and coverage of the tuple enumeration -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Graphic.Grid
open scoped Classical

variable {W : Type} (L : Numbering W)

theorem mem_slot (a : Fin (L.n+1)) (i : Fin L.n) :
    L.e i ∈ slot L a ↔ i.val = a.val := by
  unfold slot
  split
  · rw [mem_singleton, L.e.injective.eq_iff, Fin.ext_iff]
  simp only [notMem_empty, false_iff]
  omega

theorem smallSet_succ (K : ℕ) (a : Fin ((L.n+1)^(K+1))) :
    smallSet L (K+1) a = smallSet L K (row a) ∪ slot L (col a) := rfl

theorem smallSet_card (K : ℕ) (a : Fin ((L.n+1)^K)) : (smallSet L K a).card ≤ K := by
  induction K with
  | zero => exact le_rfl
  | succ K ih =>
    rw [smallSet_succ]
    refine (card_union_le _ _).trans (Nat.add_le_add (ih _) ?_)
    unfold slot
    split <;> simp

theorem smallSet_covers (K : ℕ) (S : Finset W) (h : S.card ≤ K) :
    ∃ a, smallSet L K a = S := by
  induction K generalizing S with
  | zero =>
    exact ⟨⟨0,by simp⟩,(card_eq_zero.mp (Nat.eq_zero_of_le_zero h)).symm⟩
  | succ K ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · obtain ⟨a,ha⟩ := ih ∅ (by simp)
      refine ⟨_, (smallSet_succ L K (pack a (Fin.last L.n))).trans ?_⟩
      rw [row_pack,col_pack,ha]
      simp [slot]
    obtain ⟨a,ha⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    let i := L.e.symm x
    have one : slot L i.castSucc = {x} := by
      rw [slot,dite_eq_left (show i.castSucc.val < L.n from i.isLt)]
      exact congrArg singleton (L.e.apply_symm_apply x)
    refine ⟨_, (smallSet_succ L K (pack a i.castSucc)).trans ?_⟩
    rw [row_pack,col_pack,ha,one,union_comm,singleton_union,insert_erase hx]

theorem smallSets : SmallSets := fun L K ↦ ⟨smallSet_card L K,smallSet_covers L K⟩

end GroupOptimization.GeneralDeltaIP.Stable

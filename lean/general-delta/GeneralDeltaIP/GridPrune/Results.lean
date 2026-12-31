import GeneralDeltaChallenges.GridPrune
import GeneralDeltaIP.GridHeight.Pin
import GeneralDeltaIP.WingCost.Basic

/-! # Pruning low-rank cocircuits from the bottom flat of a layer -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} {U : Space E} {J B H D : Set E}

theorem center_union (U : Space E) (J B : Set E) :
    center U (J ∪ B) = center (center U J) B := by
  ext x
  simp only [Wing.mem_center_iff,Set.forall_mem_union,and_assoc]

variable [Fintype E]

/-- A complementary flat in the contraction contains all previously pinned
labels, so the cocircuit avoids those labels and lifts without modification. -/
theorem Cocut.unpin (h : Cocut (center U J) H B) (sub : J ⊆ H) :
    Cocut U H B ∧ B ⊆ H \ J := by
  have flat := h.flat
  rw [Flat,hull_center] at flat
  have avoid : J ⊆ H \ B := Set.subset_union_right.trans
    ((sub_hull U ((H \ B) ∪ J)).trans flat.subset)
  rw [Set.union_eq_self_of_subset_right avoid] at flat
  refine ⟨⟨h.sub,flat,?_⟩,fun i hi ↦ ⟨h.sub hi,fun hj ↦ (avoid hj).2 hi⟩⟩
  have := Height.pinned_rank U avoid
  have := Height.pinned_rank U sub
  have := h.rank
  omega

namespace Pruning

theorem consume {w k m : ℕ} (sub : J ⊆ H) (cut : Cocut (center U J) H B)
    (large : ∀ B, Cocut U H B → w < 2*k * (D ∩ B).ncard)
    (budget : 2*k * (D ∩ (H \ J)).ncard ≤ m * w) :
    2*k * (D ∩ (H \ (J ∪ B))).ncard + w < m * w := by
  obtain ⟨original,rest⟩ := cut.unpin sub
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D ∩ (H \ J)) B
  have hit : D ∩ (H \ J) ∩ B = D ∩ B := by
    rw [Set.inter_assoc,Set.inter_eq_right.mpr rest]
  have left : (D ∩ (H \ J)) \ B = D ∩ (H \ (J ∪ B)) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [hit,left] at count
  rw [← count,Nat.mul_add] at budget
  have := large B original
  omega

theorem half {k : ℕ} (hk : 2 ≤ k) (cut : Cocut (center U J) H B)
    (low : k * rk (center U J) B ≤ rk (center U J) H) :
    rk (center U J) H ≤ 2 * rk (center U (J ∪ B)) H := by
  rw [center_union]
  have := Height.pinned_rank (center U J) cut.sub
  have := (Nat.mul_le_mul_right _ hk).trans low
  omega

end Pruning

theorem coPrune : CoPrune := by
  intro E _ U F H J D k m w hk sub layer large budget
  induction m generalizing J with
  | zero =>
    refine ⟨J,sub,layer,?_,by simp⟩
    intro B cut
    have := Pruning.consume sub cut large budget
    rw [zero_mul] at this
    exact (Nat.not_lt_zero _ this).elim
  | succ m ih =>
    by_cases heavy : Heavy (center U J) H k
    · refine ⟨J,sub,layer,heavy,?_⟩
      exact Nat.le_mul_of_pos_left _ (by positivity)
    unfold Heavy at heavy
    push Not at heavy
    obtain ⟨B,cut,low⟩ := heavy
    have next := Pruning.consume sub cut large budget
    rw [Nat.succ_mul m w] at next
    have step := Height.pinned_layer layer cut.sub
    rw [← center_union] at step
    obtain ⟨A,inside,top,heavy,rank⟩ :=
      ih (J ∪ B) (Set.union_subset sub cut.sub) step (by omega)
    refine ⟨A,inside,top,heavy,(Pruning.half hk cut low).trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ rank

end GroupOptimization.GeneralDeltaIP.Grid

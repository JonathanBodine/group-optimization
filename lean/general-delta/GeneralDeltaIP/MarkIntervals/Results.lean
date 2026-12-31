import GeneralDeltaIP.MarkIntervals.Segment
import GeneralDeltaIP.CutEludes.Results

/-! # Marking a trail with disjoint pairs of intervals

Each pair contributes one mark. A missing mark costs a deleted site
on its own pair. Counting only deletions on the current subtrail
keeps the recursive estimate valid for the original surviving center.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

namespace MarkIntervals

variable {V I : Type} {f : I → Dart V} {R : Finset V}
  {B : Finset (Finset (State V))} {d : ℕ} {L U W : List (State V)}

private theorem divide (walk : Trail f R (U ++ W)) :
    Trail f R U ∧ Trail f R W ∧ Disjoint (used U) (used W) := by
  have nodup := walk.2.1
  rw [List.map_append, List.nodup_append'] at nodup
  have pre : U <+: U ++ W := ⟨W, rfl⟩
  have suf : W <:+ U ++ W := ⟨U, rfl⟩
  refine ⟨⟨walk.1.prefix pre, nodup.1, fun x hx ↦ walk.2.2 x (pre.subset hx)⟩,
    ⟨walk.1.suffix suf, nodup.2.1, fun x hx ↦ walk.2.2 x (suf.subset hx)⟩, ?_⟩
  exact disjoint_left.mpr fun _ huv hw ↦ nodup.2.2 (List.mem_toFinset.mp huv)
    (List.mem_toFinset.mp hw)

private theorem charge {A X Y P Q : Finset V} {m : V} (dis : Disjoint P Q)
    (tail : (A \ Y).card ≤ (Q ∩ X).card) (keep : Disjoint P X → m ∈ Y) :
    (insert m A \ Y).card ≤ ((P ∪ Q) ∩ X).card := by
  have sub : Q ∩ X ⊆ (P ∪ Q) ∩ X := inter_subset_inter subset_union_right Subset.rfl
  by_cases mem : m ∈ Y
  · rw [insert_sdiff_of_mem _ mem]
    exact tail.trans (card_le_card sub)
  obtain ⟨v, hp, hx⟩ := not_disjoint_iff.mp (mt keep mem)
  have strict : Q ∩ X ⊂ (P ∪ Q) ∩ X := by
    refine ⟨sub, fun rev ↦ ?_⟩
    have h := rev (mem_inter.mpr ⟨mem_union_left _ hp, hx⟩)
    exact disjoint_left.mp dis hp (mem_inter.mp h).1
  rw [insert_sdiff_of_notMem _ mem]
  exact (card_insert_le _ _).trans (Nat.succ_le_of_lt (tail.trans_lt (card_lt_card strict)))

theorem select_marks (family : ∀ T ∈ B, ∃ H ⊆ R, Center f H T)
    (n : ℕ) (walk : Trail f R L) (rich : Eludes (touched B L) (2*n*(d+1))) :
    ∃ A ⊆ used L, A.card = n ∧ ∀ X : Finset V, X.card ≤ d → ∀ S, Center f (R \ X) S →
      (A \ sites S).card ≤ (used L ∩ X).card := by
  induction n generalizing L with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    rw [show 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) by ring] at rich
    obtain ⟨U, Z, rfl, left, rest⟩ := cut_eludes rich
    obtain ⟨V', W, rfl, right, tail⟩ := cut_eludes rest
    rw [← List.append_assoc] at walk ⊢
    obtain ⟨pair, suffix, dis⟩ := divide walk
    obtain ⟨m, mem, keep⟩ := choose_mark family pair left right
    obtain ⟨A, sub, card, bound⟩ := ih suffix tail
    have fresh : m ∉ A := fun hm ↦ disjoint_left.mp dis mem (sub hm)
    have union : used ((U ++ V') ++ W) = used (U ++ V') ∪ used W := by simp [used]
    rw [union]
    refine ⟨insert m A, insert_subset (mem_union_left _ mem) (sub.trans subset_union_right),
      by rw [card_insert_of_notMem fresh, card], ?_⟩
    intro X size S C
    exact charge dis (bound X size S C) (keep X size S C)

end MarkIntervals

theorem markIntervals : MarkIntervals := by
  intro V I _ f R B L d family walk rich
  obtain ⟨A, sub, card, bound⟩ := MarkIntervals.select_marks family d walk rich
  exact ⟨L, A, walk, sub, card, fun X size S C ↦
    (bound X size.le S C).trans (card_le_card inter_subset_right)⟩

end GroupOptimization.GeneralDeltaIP.Flow

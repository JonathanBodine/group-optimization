import GeneralDeltaChallenges.Simultaneous
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Choosing mutually compatible indices

Each remaining index rules out at most B others. Double counting
finds one that is also ruled out by at most B others. Selecting it
therefore consumes at most 2B+1 indices, including itself.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

namespace IndependentSet

variable {t B : ℕ} {F : Fin t → Finset (Fin t)}

private theorem few_incoming (bound : ∀ i, (F i).card ≤ B)
    (A : Finset (Fin t)) (ne : A.Nonempty) :
    ∃ i ∈ A, (A.filter (fun j ↦ i ∈ F j)).card ≤ B := by
  apply exists_le_of_sum_le ne
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, if i ∈ F j then 1 else 0 := by simp
    _ = ∑ j ∈ A, ∑ i ∈ A, if i ∈ F j then 1 else 0 := sum_comm
    _ ≤ ∑ _j ∈ A, B := by
      apply sum_le_sum
      intro j _
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact (card_le_card fun _ h ↦ (mem_filter.mp h).2).trans (bound j)

theorem select (bound : ∀ i, (F i).card ≤ B) (c : ℕ)
    (A : Finset (Fin t)) (size : c * (2*B+1) ≤ A.card) :
    ∃ S ⊆ A, S.card = c ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ F i := by
  induction c generalizing A with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ c ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨i, hi, few⟩ := few_incoming bound A (card_pos.mp (by omega))
    let incoming := A.filter (fun j ↦ i ∈ F j)
    let bad := insert i (F i ∪ incoming)
    have loss : bad.card ≤ 2*B+1 := by
      apply (card_insert_le ..).trans
      exact Nat.add_le_add_right ((card_union_le ..).trans
        ((Nat.add_le_add (bound i) few).trans_eq (two_mul B).symm)) _
    have remain : c * (2*B+1) ≤ (A \ bad).card := by
      have := card_sdiff_add_card_inter A bad
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := bad))
      omega
    obtain ⟨S, sub, card, good⟩ := ih (A \ bad) remain
    have avoid (j) (hj : j ∈ S) : j ≠ i ∧ j ∉ F i ∧ i ∉ F j := by
      obtain ⟨mem, out⟩ := mem_sdiff.mp (sub hj)
      simpa [bad, incoming, mem] using out
    refine ⟨insert i S, insert_subset hi (sub.trans sdiff_subset),
      (card_insert_of_notMem (fun h ↦ (avoid i h).1 rfl)).trans (congrArg Nat.succ card), ?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with eq | hx
    · subst x
      exact (avoid _ ((mem_insert.mp hy).resolve_left ne.symm)).2.1
    rcases mem_insert.mp hy with eq | hy
    · subst y
      exact (avoid _ hx).2.2
    exact good _ hx _ hy ne

end IndependentSet

theorem independentSet (c B : ℕ) :
    ∃ t : ℕ, c ≤ t ∧ ∀ F : Fin t → Finset (Fin t), (∀ i, (F i).card ≤ B) →
      ∃ e : Fin c ↪ Fin t, ∀ i j, i ≠ j → e j ∉ F (e i) := by
  refine ⟨c * (2*B+1), Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  intro F bound
  obtain ⟨S, _, card, good⟩ := IndependentSet.select bound c univ (by simp)
  let e := (S.equivFinOfCardEq card).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i j ne ↦
    good _ (e i).property _ (e j).property (fun h ↦ ne (e.injective (Subtype.ext h)))⟩

end GroupOptimization.GeneralDeltaIP.Flow

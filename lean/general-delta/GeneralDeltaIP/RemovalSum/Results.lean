import GeneralDeltaChallenges.RemovalSum
import Mathlib.Tactic.Linarith

/-! # Telescoping the cost of preserving a lattice member -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}
  {M b : ℚ} {B S : Finset V}

private theorem cut_insert [DecidableEq J] (B : Finset V) (A : Finset J)
    (R : J → Finset V) (i : J) :
    B \ (insert i A).biUnion R = (B \ A.biUnion R) ∩ (B \ R i) := by
  rw [biUnion_insert]
  ext x
  simp only [mem_sdiff, mem_inter, mem_union]
  tauto

theorem removalUnion : RemovalUnion := by
  classical
  intro V J _ L F M B A R b reward cap base cuts
  induction A using Finset.induction_on with
  | empty => simpa using base
  | @insert i A fresh ih =>
    obtain ⟨prev, cost⟩ := ih fun j hj ↦ cuts j (mem_insert_of_mem hj)
    obtain ⟨one, price⟩ := cuts i (mem_insert_self ..)
    rw [cut_insert, sum_insert fresh]
    refine ⟨reward.inter prev one, ?_⟩
    linarith only [reward.sup prev one, cap _ (reward.union prev one), cost, price]

/-- Starting from the intersection of the anchor and the protected set,
delete each block in turn. Previously deleted blocks miss the current
block. Consequently the union in the supermodular inequality is exactly
the anchor with the current block cut only outside the protected set. -/
private theorem cut_estimate (A : Finset J) (R : J → Finset V)
    (reward : Reward L F) (base : B ∈ L) (keep : S ∈ L)
    (disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j))
    (cuts : ∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b) :
    (∀ i ∈ A, B \ (R i \ S) ∈ L) ∧
    (B ∩ S) \ A.biUnion R ∈ L ∧
    (∑ i ∈ A, (M - F (B \ (R i \ S)))) ≤
      (A.card : ℚ) * b + (F ((B ∩ S) \ A.biUnion R) - F (B ∩ S)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using reward.inter base keep
  | @insert i A fresh ih =>
    obtain ⟨legal, prev, estimate⟩ := ih
      (fun j hj k hk ↦ disj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj ↦ cuts j (mem_insert_of_mem hj))
    obtain ⟨one, price⟩ := cuts i (mem_insert_self ..)
    let C := (B ∩ S) \ A.biUnion R
    have union : C ∪ (B \ R i) = B \ (R i \ S) := by
      ext x
      have apart : x ∈ R i → x ∉ A.biUnion R := by
        intro hx hu
        obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hu
        exact disjoint_left.mp (disj i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj fresh).symm) hx hy
      simp only [C, mem_union, mem_sdiff, mem_inter]
      tauto
    have inter : C ∩ (B \ R i) = (B ∩ S) \ (insert i A).biUnion R := by
      rw [cut_insert]
      ext x
      simp only [C, mem_inter, mem_sdiff]
      tauto
    refine ⟨?_, inter ▸ reward.inter prev one, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact union ▸ reward.union prev one
      · exact legal j hj
    · rw [sum_insert fresh, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, ← inter, ← union]
      linarith only [reward.sup prev one, estimate, price]

theorem removalSum : RemovalSum := by
  intro V J _ L F M b B S A R reward cap base keep _ disj cuts
  obtain ⟨legal, rest, estimate⟩ := cut_estimate A R reward base keep disj cuts
  exact ⟨legal, estimate.trans (by linarith only [cap _ rest])⟩

end GroupOptimization.GeneralDeltaIP.PolyHit

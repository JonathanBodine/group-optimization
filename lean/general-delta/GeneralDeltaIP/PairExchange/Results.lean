import GeneralDeltaIP.PairExchange.Hole

/-! # Interpolating between two matched sets

An exchange can expose any still covered vertex belonging only to
the first set. Earlier holes in that difference stay exposed since
an exchange adds vertices only from the second set.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B : Finset U}

theorem balancePairs (ir : ∀ x, ¬ E x x) (p : Pairs E A) (q : Pairs E B) (k : ℕ) :
    ∃ Z : Finset U, Pairs E Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧ (Z \ A).card ≤ k ∧
      min k (A \ B).card ≤ ((A \ B) \ Z).card := by
  induction k with
  | zero => exact ⟨A, p, inter_subset_left, subset_union_left, by simp⟩
  | succ k ih =>
    obtain ⟨W, pw, incl, sub, cost, holes⟩ := ih
    by_cases done : min (k+1) (A \ B).card ≤ ((A \ B) \ W).card
    · exact ⟨W, pw, incl, sub, cost.trans (Nat.le_succ _), done⟩
    have few : ((A \ B) \ W).card < (A \ B).card := by omega
    obtain ⟨x, hx, out⟩ := exists_mem_notMem_of_card_lt_card few
    have covered : x ∈ W := by_contra fun h ↦ out (mem_sdiff.mpr ⟨hx, h⟩)
    obtain ⟨Z, pz, missing, keep, inside, extra⟩ :=
      exchangeHole ir pw q covered (mem_sdiff.mp hx).2
    refine ⟨Z, pz, fun y hy ↦ keep (mem_inter.mpr ⟨incl hy, (mem_inter.mp hy).2⟩),
      inside.trans (union_subset sub subset_union_right), ?_, ?_⟩
    · have bound : Z \ A ⊆ (W \ A) ∪ (Z \ W) := by
        intro y hy
        obtain ⟨m, n⟩ := mem_sdiff.mp hy
        by_cases h : y ∈ W
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h, n⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨m, h⟩)
      exact (card_le_card bound).trans ((card_union_le _ _).trans (add_le_add cost extra))
    have strict : (A \ B) \ W ⊂ (A \ B) \ Z := by
      refine ⟨?_, fun le ↦ out (le (mem_sdiff.mpr ⟨hx, missing⟩))⟩
      intro y hy
      obtain ⟨m, n⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨m, fun h ↦ (mem_sdiff.mp m).2 ((mem_union.mp (inside h)).resolve_left n)⟩
    have := card_lt_card strict
    omega

end GroupOptimization.GeneralDeltaIP.Flow

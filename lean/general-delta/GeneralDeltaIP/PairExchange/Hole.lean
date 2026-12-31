import GeneralDeltaIP.OddRemnants.Basic

/-! # Exposing a vertex by alternating between two matchings

Remove the current pair and follow the partner's other pair if
one exists. The recursive bound counts the requested vertex even
if the alternating path ends immediately outside the first set.
This pays for at most one new vertex over the whole exchange.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B : Finset U} {x : U}

private theorem partner (ir : ∀ x, ¬ E x x) (p : Pairs E A) (hx : x ∈ A) :
    ∃ y ∈ A, x ≠ y ∧ Pairs E {x, y} ∧ Pairs E (A \ {x, y}) := by
  obtain ⟨f, pair⟩ := p
  obtain ⟨hy, e, inv⟩ := pair x hx
  have rev := (pair _ hy).2.1
  rw [inv] at rev
  refine ⟨f x, hy, fun h ↦ ir x ((congrArg (E x) h.symm).mp e), Pairs.edge e rev, f, ?_⟩
  intro z hz
  obtain ⟨m, out⟩ := mem_sdiff.mp hz
  obtain ⟨next, step, back⟩ := pair _ m
  refine ⟨mem_sdiff.mpr ⟨next, ?_⟩, step, back⟩
  intro h
  apply out
  rcases mem_insert.mp h with a | b
  · exact mem_insert_of_mem (mem_singleton.mpr (back.symm.trans (congrArg f a)))
  exact mem_insert.mpr (.inl (back.symm.trans ((congrArg f (mem_singleton.mp b)).trans inv)))

private theorem expose (ir : ∀ x, ¬ E x x) (p : Pairs E A) (q : Pairs E B) (miss : x ∉ B) :
    ∃ Z : Finset U, Pairs E Z ∧ x ∉ Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧
      (insert x Z \ A).card ≤ 1 := by
  induction A using Finset.strongInductionOn generalizing B x with
  | _ A ih =>
    by_cases hx : x ∈ A
    · obtain ⟨y, hy, ne, _, rem⟩ := partner ir p hx
      by_cases m : y ∈ B
      · obtain ⟨z, hz, _, edge, rest⟩ := partner ir q m
        have smaller : A \ {x, y} ⊂ A :=
          sdiff_ssubset (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty ..)
        obtain ⟨W, pw, free, incl, sub, count⟩ :=
          ih _ smaller rem rest (show z ∉ B \ {y, z} by simp)
        have outside : y ∉ W := fun h ↦ by simpa using sub h
        have dis : Disjoint W {y, z} := by simp [outside, free]
        refine ⟨W ∪ {y, z}, pw.join edge dis, ?_, ?_, ?_, ?_⟩
        · have xw : x ∉ W := fun h ↦ by simpa [miss] using sub h
          have diff : x ≠ z := fun e ↦ miss (e.symm ▸ hz)
          simp [xw, ne, diff]
        · intro v hv
          by_cases h : v ∈ ({y, z} : Finset U)
          · exact mem_union_right _ h
          apply mem_union_left _ (incl ?_)
          simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton] at hv h ⊢
          grind
        · intro v hv
          simp only [subset_iff, mem_union, mem_sdiff, mem_insert, mem_singleton] at sub hv ⊢
          grind
        apply le_trans (card_le_card ?_) count
        intro v hv
        simp only [mem_sdiff, mem_insert, mem_union, mem_singleton] at hv ⊢
        grind
      refine ⟨A \ {x, y}, rem, by simp, ?_, sdiff_subset.trans subset_union_left, ?_⟩
      · intro v hv
        simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton] at hv ⊢
        grind
      rw [sdiff_eq_empty_iff_subset.mpr (insert_subset hx sdiff_subset)]
      simp
    refine ⟨A, p, hx, inter_subset_left, subset_union_left, ?_⟩
    have sub : insert x A \ A ⊆ {x} := by
      intro v hv
      obtain ⟨m, n⟩ := mem_sdiff.mp hv
      exact mem_singleton.mpr ((mem_insert.mp m).resolve_right n)
    exact (card_le_card sub).trans_eq (card_singleton _)

theorem exchangeHole (ir : ∀ x, ¬ E x x) (p : Pairs E A) (q : Pairs E B)
    {x : U} (hx : x ∈ A) (miss : x ∉ B) :
    ∃ Z : Finset U, Pairs E Z ∧ x ∉ Z ∧ A ∩ B ⊆ Z ∧ Z ⊆ A ∪ B ∧ (Z \ A).card ≤ 1 := by
  obtain ⟨Z, pair, out, incl, sub, count⟩ := expose ir p q miss
  have eq : insert x Z \ A = Z \ A := by
    ext v
    by_cases h : v = x <;> simp [h, hx]
  rw [eq] at count
  exact ⟨Z, pair, out, incl, sub, count⟩

end GroupOptimization.GeneralDeltaIP.Flow

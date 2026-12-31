import GeneralDeltaIP.PairExchange.Results

/-! # Interpolating matchings with two prescribed sets of holes

Each matching misses one set of terminals and up to p defects.
Exchange n+p vertices so that even if p of the new holes are
defects, at least n terminals of the second set are exposed.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.BalancePorts

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {M N A B X Y : Finset U} {n p : ℕ}

private theorem cover_count [DecidableEq U] {S T R : Finset U} (sub : S ⊆ T ∪ R) :
    S.card ≤ T.card + R.card := (card_le_card sub).trans (card_union_le ..)

theorem interpolate (ir : ∀ x, ¬ E x x) (first : Pairs E M) (second : Pairs E N)
    (left : ∀ x, x ∉ M ↔ x ∈ A ∨ x ∈ X) (right : ∀ x, x ∉ N ↔ x ∈ B ∨ x ∈ Y)
    (dis : Disjoint A B) (a : 2*(n+p) ≤ A.card) (b : 2*(n+p) ≤ B.card)
    (hx : X.card ≤ p) (hy : Y.card ≤ p) :
    ∃ Z : Finset U, Pairs E Z ∧ n ≤ (A \ Z).card ∧ n ≤ (B \ Z).card ∧
      ∀ x, x ∉ Z → x ∉ A → x ∉ B → x ∈ X ∨ x ∈ Y := by
  have many : n+p ≤ (M \ N).card := by
    have sub : B ⊆ (M \ N) ∪ X := by
      intro x xb
      by_cases xm : x ∈ M
      · exact mem_union_left _ (mem_sdiff.mpr ⟨xm, (right x).mpr (.inl xb)⟩)
      exact mem_union_right _ (((left x).mp xm).resolve_left fun xa ↦ disjoint_left.mp dis xa xb)
    have := cover_count sub
    omega
  obtain ⟨Z, pairs, keep, _, gained, lost⟩ := balancePairs ir first second (n+p)
  rw [min_eq_left many] at lost
  refine ⟨Z, pairs, ?_, ?_, ?_⟩
  · have sub : A ⊆ (A \ Z) ∪ (Z \ M) := by
      intro x xa
      by_cases xz : x ∈ Z
      · exact mem_union_right _ (mem_sdiff.mpr ⟨xz, (left x).mpr (.inl xa)⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨xa, xz⟩)
    have := cover_count sub
    omega
  · have sub : (M \ N) \ Z ⊆ (B \ Z) ∪ Y := by
      intro x h
      obtain ⟨m, out⟩ := mem_sdiff.mp h
      rcases (right x).mp (mem_sdiff.mp m).2 with good | bad
      · exact mem_union_left _ (mem_sdiff.mpr ⟨good, out⟩)
      exact mem_union_right _ bad
    have := cover_count sub
    omega
  intro x miss xa xb
  by_cases m : x ∈ M
  · have out : x ∉ N := fun t ↦ miss (keep (mem_inter.mpr ⟨m, t⟩))
    exact Or.inr (((right x).mp out).resolve_left xb)
  exact Or.inl (((left x).mp m).resolve_left xa)

end GroupOptimization.GeneralDeltaIP.Flow.BalancePorts

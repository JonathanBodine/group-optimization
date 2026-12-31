import GeneralDeltaChallenges.TypePacking

/-!
# Covering admissible supports by rare types

Take every allowed label whose type occurs at most `k` times. A support
avoiding these labels would admit `k + 1` disjoint replacements, using
one representative of each required type in each replacement.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

/-- Choose the representatives independently in each fiber. Indices of
different types cannot select the same label. -/
private theorem representatives {V : Type} [DecidableEq V] {c n : ℕ}
    (τ : V → Fin c) (F : Finset V) (A : Finset (Fin c))
    (enough : ∀ t ∈ A, n ≤ (F.filter fun v ↦ τ v = t).card) :
    ∃ f : Fin n → Finset V, (∀ i, f i ⊆ F ∧ A ⊆ (f i).image τ) ∧
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  let fiber (t : A) := F.filter fun v ↦ τ v = t.val
  have emb (t : A) : Nonempty (Fin n ↪ ↥(fiber t)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact enough t t.property
  let pick (t : A) := Classical.choice (emb t)
  let label (i : Fin n) (t : A) := (pick t i).val
  have spec (i t) : label i t ∈ F ∧ τ (label i t) = t.val :=
    mem_filter.mp (pick t i).property
  refine ⟨fun i ↦ univ.image (label i), ?_, ?_⟩
  · intro i
    constructor
    · intro v hv
      obtain ⟨t, _, rfl⟩ := mem_image.mp hv
      exact (spec i t).1
    · intro t ht
      let a : A := ⟨t, ht⟩
      exact mem_image.mpr ⟨label i a, mem_image_of_mem _ (mem_univ a), (spec i a).2⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    obtain ⟨u, _, eq⟩ := mem_image.mp hj
    have same : u = t := Subtype.ext
      ((spec j u).2.symm.trans ((congrArg τ eq).trans (spec i t).2))
    subst u
    exact ne ((pick t).injective (Subtype.ext eq.symm))

theorem typeCover : TypeCover := by
  intro V _ _ c k τ F P lim allowed replace
  let fiber (t : Fin c) := F.filter fun v ↦ τ v = t
  let rare := univ.filter fun t ↦ (fiber t).card ≤ k
  refine ⟨rare.biUnion fiber, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp ht).1
  · have bound : rare.card ≤ c := by simpa using card_le_univ rare
    exact (card_biUnion_le_card_mul rare fiber k (fun _ ht ↦ (mem_filter.mp ht).2)).trans
      (Nat.mul_le_mul_right k bound)
  · intro S hs
    by_contra miss
    have enough (t) (ht : t ∈ S.image τ) : k + 1 ≤ (fiber t).card := by
      apply Nat.lt_of_not_ge
      intro small
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      apply miss
      refine ⟨v, mem_inter.mpr ⟨mem_biUnion.mpr ⟨τ v, ?_, ?_⟩, hv⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, small⟩
      · exact mem_filter.mpr ⟨allowed S hs hv, rfl⟩
    obtain ⟨f, spec, pair⟩ := representatives τ F (S.image τ) enough
    exact Nat.not_succ_le_self k (lim _ f
      (fun i ↦ replace S hs _ (spec i).1 (spec i).2) pair)

end GroupOptimization.GeneralDeltaIP.Packing

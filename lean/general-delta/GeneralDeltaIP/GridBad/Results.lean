import GeneralDeltaIP.GridBad.Basic

/-! # Bounding the number of strands with a silent proper subset

Two such subsets from distinct strands cannot have the same record.
Otherwise their union would be a dependency cutting a strand in two.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

theorem badLimit_of_laws (laws : ResponseLaws) : BadLimit := by
  intro E _ U X Y P Q t f w z H W Z σ tab win
  let bad := {C ∈ Q | ¬ MinimalSum w W C}
  have witness (C : bad) : ∃ S ⊂ C.val, S.Nonempty ∧ silent w W S := by
    by_contra none
    exact C.property.2 ⟨Bad.strand laws tab win (win.sub C.property.1),
      fun S ss ne silentS ↦ none ⟨S,ss,ne,silentS⟩⟩
  choose S strict ne quiet using witness
  have inside (C : bad) : S C ⊆ ⋃₀ Q :=
    (strict C).1.trans (Set.subset_sUnion_of_mem C.property.1)
  have inj : Function.Injective (fun C ↦ Bad.code X w H (S C)) := by
    intro C D same
    apply Subtype.ext
    by_contra diff
    have c := win.sub C.property.1
    have d := win.sub D.property.1
    have dis := tab.bundle.apart C c D d diff
    have dep := Bad.same laws tab win (inside C) (inside D) (quiet C) (quiet D)
      (dis.mono (strict C).1 (strict D).1) same
    have sub := (Set.union_subset (inside C) (inside D)).trans (Set.sUnion_mono win.sub)
    rcases tab.bundle.whole _ sub dep C c with empty | full
    · obtain ⟨i,hi⟩ := ne C
      exact empty.subset ⟨.inl hi,(strict C).1 hi⟩
    exact (strict C).2 fun i hi ↦ (full hi).resolve_right
      (fun hit ↦ Set.disjoint_left.mp dis hi ((strict D).1 hit))
  have bound := Fintype.card_le_of_injective _ inj
  change bad.ncard ≤ sumBudget t
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine bound.trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun, ZMod.card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, tab.left, sumBudget, pow_add]
  simp [RowType]

end GroupOptimization.GeneralDeltaIP.Grid

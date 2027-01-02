import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ExtractionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem majorityCut_aux_vote {I L : Set F} {S A : Set E} {j : F}
    (h : FollowsMajority I S L A {j}) : (j ∈ L ↔ j ∈ I) ∧ ∀ e ∈ A, e ∈ S ↔ j ∈ I := by
  rcases h with ⟨sub, mem, le⟩ | ⟨sub, mem, le⟩
  · have hj : j ∈ I := by
      by_contra hn
      rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hn),
        show {j} \ I = {j} from Set.Subset.antisymm Set.sdiff_subset
          (Set.singleton_subset_iff.mpr ⟨rfl, hn⟩),
        Set.ncard_singleton, Set.ncard_empty] at le
      omega
    exact ⟨iff_of_true (mem rfl) hj, fun e he ↦ iff_of_true (sub he) hj⟩
  have hj : j ∉ I := by
    intro hj
    have ss := Set.singleton_subset_iff.mpr hj
    rw [Set.inter_eq_self_of_subset_left ss, Set.sdiff_eq_empty.mpr ss,
      Set.ncard_singleton, Set.ncard_empty] at le
    omega
  exact ⟨iff_of_false (mem rfl) hj, fun e he ↦ iff_of_false (sub he) hj⟩

theorem majorityCut_aux_support [Fintype F] {V : BinarySpace E} {Vbar : BinarySpace F}
    {D : Compression E F} (compression : D.Realizes V Vbar) {I L : Set F} {S : Set E}
    (h : MajorityAssignment D I S L) {y : F → ZMod 2}
    (hy : y ∈ Pair.onSet Vbar I) : support y ⊆ L := by
  obtain ⟨mem, sub⟩ := Pair.mem_onSet.mp hy
  intro k
  obtain ⟨e | ⟨i, j⟩, rfl⟩ := D.coord.surjective k
  · exact fun nz ↦ (majorityCut_aux_vote (h.untouched e)).1.mpr (sub nz)
  intro nz
  let label := fun t : (D.device i).marks ↦ D.coord (.inr ⟨i, t⟩)
  have inj : Injective label := fun t u eq ↦
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj (D.coord.injective eq))).2
  have hj : label j ∈ I := sub nz
  rcases h.devices i with ⟨ne, one⟩ | ⟨a, b, A, _, eq, _, l, r⟩
  · let J := Set.range label
    rcases one with ⟨_, left, _⟩ | ⟨_, _, vote⟩
    · exact left ⟨j, rfl⟩
    have size : J.ncard ≠ 2 := by
      rw [show J = Set.range label from rfl, Set.ncard_range_of_injective inj, Nat.card_coe_set_eq]
      exact ne
    have two : ¬ (J \ I).Subsingleton := by
      intro small
      have le := Set.ncard_le_one_iff_subsingleton.mpr small
      have pos : 0 < (J ∩ I).ncard := by
        have h₁ := Set.ncard_le_ncard
          (show {label j} ⊆ J ∩ I from Set.singleton_subset_iff.mpr ⟨⟨j, rfl⟩, hj⟩)
        rw [Set.ncard_singleton] at h₁
        exact h₁
      have sum := Set.ncard_inter_add_ncard_sdiff_eq_ncard J I
      change (J ∩ I).ncard ≤ (J \ I).ncard at vote
      omega
    obtain ⟨_, ⟨⟨a, rfl⟩, ha⟩, _, ⟨⟨b, rfl⟩, hb⟩, diff⟩ := Set.not_subsingleton_iff.mp two
    have ab : a.val ≠ b.val := fun eq ↦ diff (congrArg label (Subtype.ext eq))
    obtain ⟨z, hz⟩ := compression.1 y mem i
    have za : a.val z = 0 := (hz a).symm.trans (by_contra fun k ↦ ha (sub k))
    have zb : b.val z = 0 := (hz b).symm.trans (by_contra fun k ↦ hb (sub k))
    exfalso
    apply nz
    rw [hz j]
    rcases extraction_aux_four a.property.1 b.property.1 ab j.val with eq | eq | eq | eq <;>
      simp [eq, za, zb]
  have inpair : j.val ∈ ({a.val, b.val} : Set InputForm) := eq ▸ j.property
  rcases inpair with h | h
  · have same : j = a := Subtype.ext h
    subst j
    exact (majorityCut_aux_vote l).1.mpr hj
  have same : j = b := Subtype.ext h
  subst j
  exact (majorityCut_aux_vote r).1.mpr hj

end GroupOptimization.DeltaModularIP.Reduction
end

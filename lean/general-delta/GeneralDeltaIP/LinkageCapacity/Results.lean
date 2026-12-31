import GeneralDeltaChallenges.LinkageBarrier

/-! # Counting disjoint sets through their separator contacts -/

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Traversal Function
open scoped Classical

variable {V : Type} {K : Set V} {P : Set (Set V)}

private theorem contacts (dis : P.Pairwise Disjoint) (hit : ∀ S ∈ P, meets K S) :
    ∃ f : P → K, Injective f ∧ ∀ S, (f S).val ∈ S.val := by
  choose x mem using fun S : P ↦ hit S.val S.property
  let f (S : P) : K := ⟨x S,(mem S).1⟩
  refine ⟨f,?_,fun S ↦ (mem S).2⟩
  intro S T eq
  apply Subtype.ext
  by_contra ne
  have same : x S = x T := congrArg Subtype.val eq
  exact Set.disjoint_left.mp (dis S.property T.property ne) (mem S).2 (same.symm ▸ (mem T).2)

theorem capacity : Capacity := by
  intro V _ K P dis hit
  obtain ⟨f,inj,_⟩ := contacts dis hit
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f inj

/-- Equality makes any choice of contacts exhaustive. Disjointness then
forces each separator vertex to be the unique contact of its set. -/
theorem saturate : Saturate := by
  intro V _ K P dis hit le
  obtain ⟨f,inj,mem⟩ := contacts dis hit
  have count : Fintype.card P = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact le_antisymm (capacity K P dis hit) le
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,count⟩)
  have inside (i : K) : i.val ∈ (e.symm i).val := by
    have h : (e (e.symm i)).val ∈ (e.symm i).val := mem _
    rwa [e.apply_symm_apply] at h
  refine ⟨e.symm,fun i ↦ Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨i.property,inside i⟩)⟩
  rintro x ⟨hx,memX⟩
  let j : K := ⟨x,hx⟩
  have same : e.symm j = e.symm i := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (dis (e.symm j).property (e.symm i).property ne) (inside j) memX
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (e.symm.injective same))

end GroupOptimization.GeneralDeltaIP.Linkage

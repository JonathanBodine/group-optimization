module

public import GroupOptimization.FirstAppendices.Affine

/-!
# The five-subsets in the punctured design

Counting the union of the disjoint families of five-subsets proves
coverage. This supplies both sides of the transversal bound.
-/

@[expose] public section

namespace GroupOptimization.Witt

open Finset

private theorem design {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    (B : I → Finset V) (sep : ∀ ⦃i j⦄, i ≠ j → (B i ∩ B j).card ≤ 4)
    (count : (Fintype.card V).choose 5 = ∑ i, (B i).card.choose 5)
    {S : Finset V} (h : S.card = 5) : ∃! i, S ⊆ B i := by
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i ↦ (B i).powersetCard 5) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun T hs ht ↦ ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    have := (card_le_card (subset_inter hs (mem_powersetCard.mp ht).1)).trans (sep hij)
    omega
  have covers : (univ.biUnion fun i ↦ (B i).powersetCard 5) =
      (univ : Finset V).powersetCard 5 := by
    apply eq_of_subset_of_card_le
    · intro T ht
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
    · rw [card_biUnion dis]
      simp only [card_powersetCard,card_univ,count,le_refl]
  have hs : S ∈ (univ : Finset V).powersetCard 5 :=
    mem_powersetCard.mpr ⟨subset_univ _,h⟩
  rw [← covers] at hs
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
  have ht := (mem_powersetCard.mp hi).1
  refine ⟨i,ht,fun j hj ↦ ?_⟩
  by_contra hn
  have := (card_le_card (subset_inter hj ht)).trans (sep hn)
  omega

theorem unique_block {S : Finset Point} (h : S.card = 5) : ∃! i, S ⊆ block i := by
  refine design block (fun _ _ ↦ small_intersection) ?_ h
  simp [block_card,Fintype.sum_prod_type,Fin.sum_univ_three,units_card]
  decide +kernel

/-- Original vertices forced by a block group. -/
def forced (i : Index) := (block i)ᶜ

theorem forced_card (i : Index) : 15 ≤ (forced i).card ∧ (forced i).card ≤ 16 := by
  rw [forced,card_compl,block_card,point_count]
  split <;> decide

theorem forced_nonempty (i : Index) : (forced i).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide) (forced_card i).1)

theorem extend_five {P : Finset Point} (h : P.card ≤ 5) :
    ∃ S : Finset Point, P ⊆ S ∧ S.card = 5 := by
  obtain ⟨S,hp,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) h (by simp)
  exact ⟨S,hp,hc⟩

theorem avoid {P : Finset Point} (h : P.card ≤ 5) :
    ∃ i, Disjoint (forced i) P := by
  obtain ⟨S,hp,hc⟩ := extend_five h
  obtain ⟨i,hi,_⟩ := unique_block hc
  exact ⟨i,disjoint_left.mpr fun _ hx hy ↦ (mem_compl.mp hx) (hi (hp hy))⟩

theorem hit : ∃ P : Finset Point, P.card = 6 ∧ ∀ i, (forced i ∩ P).Nonempty := by
  obtain ⟨S,_,hc⟩ := extend_five (P := ∅) (by simp)
  obtain ⟨i,hi,hu⟩ := unique_block hc
  obtain ⟨x,hx⟩ := forced_nonempty i
  have hn : x ∉ S := fun h ↦ mem_compl.mp hx (hi h)
  refine ⟨insert x S,by rw [card_insert_of_notMem hn,hc],fun j ↦ ?_⟩
  by_cases h : S ⊆ block j
  · rw [hu j h]
    exact ⟨x,mem_inter.mpr ⟨hx,mem_insert_self ..⟩⟩
  obtain ⟨y,hy,hn⟩ := not_subset.mp h
  exact ⟨y,mem_inter.mpr ⟨mem_compl.mpr hn,mem_insert_of_mem hy⟩⟩

end GroupOptimization.Witt

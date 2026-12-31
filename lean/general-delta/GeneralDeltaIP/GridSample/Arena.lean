import GeneralDeltaIP.GridSample.Link

/-! # Sampling one link for every bipartition of the terminals -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Finset
open scoped Classical

namespace Sample

variable {E : Type} [Fintype E] {U : Space E} {W T S R : Set E} {p d h : ℕ}

theorem connects (linked : FullyLinked U T) (s : S ⊆ T) (r : R ⊆ T)
    (ls : p ≤ S.ncard) (lr : p ≤ R.ncard) : Connects U S R p := by
  intro A sub dis
  have left : S ⊆ T ∩ A := Set.subset_inter s sub
  have right : R ⊆ T \ A := fun i hi ↦ ⟨r hi,Set.disjoint_left.mp dis.symm hi⟩
  have order := linked A
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at order
  exact (le_min (ls.trans (Set.ncard_le_ncard left)) (lr.trans (Set.ncard_le_ncard right))).trans order

/-- The link only depends on the partition induced on the sample, so the
same choice works for every cut inducing this partition. -/
theorem one (trim : Trim U d h) (linked : FullyLinked U T) (w : W ⊆ T) (p : ℕ) (A : Set E) :
    ∃ J : Set E, J.ncard ≤ h * 2^p ∧
      (A ⊆ W → p ≤ A.ncard → p ≤ (W \ A).ncard →
        ∀ D, Disjoint (W ∪ J) D → Connects (free U D) A (W \ A) (p-d)) := by
  by_cases ok : A ⊆ W ∧ p ≤ A.ncard ∧ p ≤ (W \ A).ncard
  · obtain ⟨S,sub,size⟩ := Set.exists_subset_card_eq ok.2.1
    have dis : Disjoint S (W \ A) := Set.disjoint_left.mpr fun _ hs h ↦ h.2 (sub hs)
    have con := connects linked (sub.trans (ok.1.trans w)) (Set.sdiff_subset.trans w)
      size.ge ok.2.2
    obtain ⟨J,small,keep⟩ := shortLink U S (W \ A) p d h trim size dis con
    refine ⟨J,small,fun _ _ _ D away X ax sep ↦ ?_⟩
    have inc : S ∪ (W \ A) ⊆ W := Set.union_subset (sub.trans ok.1) Set.sdiff_subset
    exact keep D (away.mono_left (Set.union_subset_union_left _ inc)) X (sub.trans ax) sep
  exact ⟨∅,by simp,fun a l r ↦ (ok ⟨a,l,r⟩).elim⟩

end Sample

theorem smallSample : SmallSample := by
  intro E _ U T W p d h trim linked w size
  choose J small keep using Sample.one trim linked w p
  let part := fun A : Finset E ↦ (J (A : Set E)).toFinset
  let arena := W.toFinset.powerset.biUnion part
  let X := W ∪ (arena : Set E)
  have limit (A) (_ : A ∈ W.toFinset.powerset) : (part A).card ≤ h * 2^p := by
    unfold part
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact small _
  have cost : arena.card ≤ 2^(6*p) * (h * 2^p) := by
    refine (card_biUnion_le_card_mul _ _ _ limit).trans (Nat.mul_le_mul_right _ ?_)
    rw [card_powerset,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨X,?_,Set.subset_union_left,?_⟩
  · apply (Set.ncard_union_le _ _).trans
    rw [size,Set.ncard_coe_finset]
    exact Nat.add_le_add_left cost _
  intro A left right
  have sub : W ∩ A ⊆ W := Set.inter_subset_left
  have inc : J (W ∩ A) ⊆ (arena : Set E) := by
    intro i hi
    apply mem_biUnion.mpr
    refine ⟨(W ∩ A).toFinset,mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr sub),?_⟩
    simpa [part] using hi
  have off : Disjoint (W ∪ J (W ∩ A)) Xᶜ :=
    Set.disjoint_left.mpr fun _ mem out ↦ out (Set.union_subset_union_right W inc mem)
  have diff : W \ (W ∩ A) = W \ A := by ext; simp
  apply keep (W ∩ A) sub left (by rwa [diff]) _ off A Set.inter_subset_right
  rw [diff]
  exact Set.disjoint_left.mpr fun _ a h ↦ h.2 a

end GroupOptimization.GeneralDeltaIP.Grid

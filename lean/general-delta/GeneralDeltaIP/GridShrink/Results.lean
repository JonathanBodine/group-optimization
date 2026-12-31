import GeneralDeltaIP.GridShrink.Basic

/-! # Shrinking one terminal set to the connectivity bound

A terminal subset linked at its own cardinality has a largest tight
separating shore, since tight shores are closed under union. Every
terminal outside this shore can be added while retaining linkage at
the new cardinality.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations
open scoped Classical

private theorem enlarge {E : Type} [Fintype E] {U : Space E} {S T X : Set E} {g : ℕ}
    (sep : Disjoint S T) (linked : Connects U S T g) (sub : X ⊆ S)
    (ok : Connects U X T X.ncard) (small : X.ncard < g) :
    ∃ x ∈ S, x ∉ X ∧ Connects U (insert x X) T (X.ncard + 1) := by
  let cuts := {A : Set E | X ⊆ A ∧ Disjoint A T ∧ cutOrder U A ≤ X.ncard}
  have start : X ∈ cuts := ⟨Set.Subset.rfl,sep.mono_left sub,Many.order_le _ _⟩
  obtain ⟨A,⟨xa,at',low⟩,big⟩ := Set.exists_max_image cuts Set.ncard cuts.toFinite ⟨_,start⟩
  have missing : ¬ S ⊆ A := fun sa ↦ small.not_ge ((linked _ sa at').trans low)
  obtain ⟨x,hx,off⟩ := Set.not_subset.mp missing
  refine ⟨x,hx,fun h ↦ off (xa h),?_⟩
  intro B incl bt
  by_contra! fail
  have xb := (Set.subset_insert x X).trans incl
  have inter := ok (A ∩ B) (Set.subset_inter xa xb) (at'.mono_left Set.inter_subset_left)
  have sm := cutOrder_submodular U A B
  have good : A ∪ B ∈ cuts := ⟨xa.trans Set.subset_union_left,
    Set.disjoint_union_left.mpr ⟨at',bt⟩,by omega⟩
  have eq := Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ good)
  exact off (eq.ge (.inr (incl (Set.mem_insert x X))))

theorem shrink : Shrink := by
  intro E _ U S T g sep linked
  let choices := {X : Set E | X ⊆ S ∧ X.ncard ≤ g ∧ Connects U X T X.ncard}
  have empty : ∅ ∈ choices := ⟨Set.empty_subset _,by simp,fun _ _ _ ↦ by simp⟩
  obtain ⟨X,⟨sub,le,ok⟩,best⟩ :=
    Set.exists_max_image choices Set.ncard choices.toFinite ⟨_,empty⟩
  rcases le.eq_or_lt with eq|lt
  · exact ⟨X,sub,eq,eq ▸ ok⟩
  obtain ⟨x,hx,off,more⟩ := enlarge sep linked sub ok lt
  have count := Set.ncard_insert_of_notMem off
  have good : insert x X ∈ choices :=
    ⟨Set.insert_subset hx sub,count.trans_le lt,by rwa [count]⟩
  have := best _ good
  omega

end GroupOptimization.GeneralDeltaIP.Grid

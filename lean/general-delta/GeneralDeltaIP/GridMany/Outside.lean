import GeneralDeltaChallenges.GridLinks
import GeneralDeltaIP.TangleClosure.Cut
import GeneralDeltaIP.Width.Basic

/-! # Selecting labels to represent a shore

Choose as many labels in a shore as possible subject to the cut order
of each subset bounding the number chosen there. Each label lies in a
tight subset, since otherwise it could be added. Tight subsets are
closed under union, so the shore itself is tight.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Many

open Binary
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {X Z : Set E}

theorem order_le (U : Submodule K (E → K)) (X : Set E) : cutOrder U X ≤ X.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact cutOrder_le_card U X

def Fits (U : Submodule K (E → K)) (X Z : Set E) :=
  ∀ A ⊆ X, (Z ∩ A).ncard ≤ cutOrder U A

private theorem tight_union (fit : Fits U X Z) {A B : Set E} (ha : A ⊆ X) (hb : B ⊆ X)
    (ta : (Z ∩ A).ncard = cutOrder U A) (tb : (Z ∩ B).ncard = cutOrder U B) :
    (Z ∩ (A ∪ B)).ncard = cutOrder U (A ∪ B) := by
  have le := fit (A ∩ B) (Set.inter_subset_left.trans ha)
  have sum := Set.ncard_union_add_ncard_inter (Z ∩ A) (Z ∩ B)
  rw [← Set.inter_union_distrib_left,
    show (Z ∩ A) ∩ (Z ∩ B) = Z ∩ (A ∩ B) by ext; simp; tauto] at sum
  have sub := cutOrder_submodular U A B
  exact le_antisymm (fit _ (Set.union_subset ha hb)) (by omega)

private theorem tight_cover (fit : Fits U X Z)
    (maximal : ∀ x ∈ X, x ∉ Z → ¬ Fits U X (insert x Z)) (x : E) (hx : x ∈ X) :
    ∃ A ⊆ X, x ∈ A ∧ (Z ∩ A).ncard = cutOrder U A := by
  by_cases hit : x ∈ Z
  · have sub := Set.singleton_subset_iff.mpr hx
    refine ⟨{x},sub,rfl,le_antisymm (fit _ sub) ?_⟩
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hit)]
    exact order_le U _
  have bad := maximal x hx hit
  unfold Fits at bad
  push Not at bad
  obtain ⟨A,sub,lt⟩ := bad
  have inside : x ∈ A := by
    by_contra off
    have eq : insert x Z ∩ A = Z ∩ A := by
      ext y
      simp only [Set.mem_inter_iff,Set.mem_insert_iff]
      grind
    rw [eq] at lt
    exact lt.not_ge (fit A sub)
  have eq : insert x Z ∩ A = insert x (Z ∩ A) := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_insert_iff]
    grind
  rw [eq] at lt
  have bound := Set.ncard_insert_le x (Z ∩ A)
  exact ⟨A,sub,inside,le_antisymm (fit A sub) (by omega)⟩

theorem representatives (U : Submodule K (E → K)) (X : Set E) :
    ∃ Z ⊆ X, Z.ncard = cutOrder U X ∧ Fits U X Z := by
  let F := {Z : Set E | Z ⊆ X ∧ Fits U X Z}
  have empty : ∅ ∈ F := ⟨Set.empty_subset _,fun _ _ ↦ by simp⟩
  obtain ⟨Z,⟨sub,fit⟩,best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  have maximal (x) (hx : x ∈ X) (off : x ∉ Z) : ¬ Fits U X (insert x Z) := by
    intro ok
    have le := best _ ⟨Set.insert_subset hx sub,ok⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  let G := {A : Set E | A ⊆ X ∧ (Z ∩ A).ncard = cutOrder U A}
  have zero : ∅ ∈ G := ⟨Set.empty_subset _,by simp⟩
  obtain ⟨A,⟨ax,ta⟩,big⟩ := Set.exists_max_image G Set.ncard G.toFinite ⟨_,zero⟩
  have full : X ⊆ A := by
    intro x hx
    obtain ⟨B,bx,hit,tb⟩ := tight_cover fit maximal x hx
    have le := big _ ⟨Set.union_subset ax bx,tight_union fit ax bx ta tb⟩
    exact (Set.eq_of_subset_of_ncard_le Set.subset_union_left le).symm.subset (.inr hit)
  rw [Set.Subset.antisymm ax full,Set.inter_eq_self_of_subset_left sub] at ta
  exact ⟨Z,sub,ta,fit⟩

end GroupOptimization.GeneralDeltaIP.Grid.Many

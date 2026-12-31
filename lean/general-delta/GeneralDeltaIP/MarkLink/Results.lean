import GeneralDeltaIP.MarkLink.Step

/-! # Preserving a lower bound on the order separating two shores -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Module

namespace Linking

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {Q Z X M H : Set ι} {k : ℕ}

theorem start (sub : Q ⊆ X) (order : ∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) :
    Bound B Q Xᶜ (X \ Q) ∅ k := by
  intro A C qa zc _ _ cover
  have left := order (X ∩ A) (Set.subset_inter sub qa) Set.inter_subset_left
  have right : (X ∩ A)ᶜ ⊆ C := by
    intro i hi
    by_cases hx : i ∈ X
    · have na : i ∉ A := fun h ↦ hi ⟨hx,h⟩
      exact (cover ⟨hx,fun h ↦ na (qa h)⟩).resolve_left na
    exact zc hx
  have empty : rk B ∅ = 0 := by
    have bot : project B ∅ = ⊥ := by
      refine eq_bot_iff.mpr (fun x _ ↦ ?_)
      rw [Submodule.mem_bot]
      exact funext fun i ↦ i.property.elim
    rw [rk,bot,finrank_bot]
  rw [empty,add_zero]
  refine (Nat.add_le_add left (finrank_project_le B _)).trans ?_
  rw [cutOrder_add_finrank]
  exact Nat.add_le_add (mono B Set.inter_subset_right) (mono B right)

theorem Bound.finish (h : Bound B Q Z M H k) :
    ∃ P ⊆ M ∪ H, Bound B Q Z ∅ P k := by
  induction M, Set.toFinite M using Set.Finite.induction_on generalizing H with
  | empty => exact ⟨H,Set.subset_union_right,h⟩
  | @insert e M _ _ ih =>
    rcases h.step with del | con
    · obtain ⟨P,hp,ok⟩ := ih del
      exact ⟨P,hp.trans (Set.union_subset_union_left _ (Set.subset_insert e M)),ok⟩
    obtain ⟨P,hp,ok⟩ := ih con
    rw [show M ∪ insert e H = insert e M ∪ H by ext; simp; tauto] at hp
    exact ⟨P,hp,ok⟩

end Linking

theorem link : Link := by
  intro ι _ B X Q k sub order
  obtain ⟨H,hH,ok⟩ := (Linking.start sub order).finish
  rw [Set.union_empty] at hH
  refine ⟨H,hH,?_⟩
  have res := ok (Q ∪ H) (Xᶜ ∪ H) Set.subset_union_left Set.subset_union_left
    Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
  rwa [Set.empty_union] at res

end GroupOptimization.GeneralDeltaIP.Mark

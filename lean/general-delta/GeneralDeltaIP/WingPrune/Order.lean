import GeneralDeltaChallenges.WingPrune
import GeneralDeltaIP.WingFamily.Results
import GeneralDeltaIP.WingChop.Results

/-! # Comparing the order of a group before and after pruning -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} [Fintype ι]

private theorem project_all (B : Submodule (ZMod 2) (ι → ZMod 2)) :
    finrank (ZMod 2) (project B Set.univ) = finrank (ZMod 2) B := by
  have h : finrank (ZMod 2) (project B ∅) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using (project B ∅).finrank_le)
  have eq := cutOrder_add_finrank B ∅
  rw [Set.compl_empty] at eq
  simpa [h] using eq.symm

omit [Fintype ι] in
private theorem regions (p : ι → C) {Y Z : Finset C} (h : Disjoint Y Z) :
    Disjoint (region p Y) (region p Z) :=
  Set.disjoint_left.mpr fun _ hy hz ↦ Finset.disjoint_left.mp h hy hz

theorem orderDrop : OrderDrop := by
  intro ι C _ _ B p Y Z A hy hd abs tight
  have yz := regions p hy
  have da := regions p hd
  rw [region_union] at da
  have h₁ := chopRank B (region p Y) (region p Z) (region p A)
  have h₂ := chopRank B (region p Y) (region p Z) (region p A)ᶜ
  have h₃ := chopRank B (region p Y) (region p Z) Set.univ
  have h₄ := cutOrder_add_finrank (chop B (region p Y) (region p Z)) (region p A)
  have h₅ := cutOrder_add_finrank B (region p Y)
  have h₆ := cutOrder_add_finrank B (region p Y ∪ region p A)
  simp only [order, region_union] at tight
  have eq {S T : Set ι} (h : S = T) :
      finrank (ZMod 2) (project B S) = finrank (ZMod 2) (project B T) :=
    congrArg (fun X ↦ finrank (ZMod 2) (project B X)) h
  have e₁ := eq (region_union p A Z)
  have e₂ := eq ((region_union p A Y).trans (Set.union_comm _ _))
  have e₃ := eq (show (region p A \ region p Y) ∪ region p Z =
      region p A ∪ region p Z by
    ext i
    have g : i ∈ region p A → i ∉ region p Y ∪ region p Z := fun h ↦ Set.disjoint_left.mp da h
    simp only [Set.mem_sdiff, Set.mem_union] at g ⊢
    tauto)
  have e₄ := eq (show ((region p A)ᶜ \ region p Y) ∪ region p Z =
      (region p Y ∪ region p A)ᶜ by
    ext i
    have h : i ∈ region p Y → i ∉ region p Z := fun h ↦ Set.disjoint_left.mp yz h
    have g : i ∈ region p A → i ∉ region p Y ∪ region p Z := fun h ↦ Set.disjoint_left.mp da h
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff] at g ⊢
    tauto)
  have e₅ := eq (show (Set.univ \ region p Y) ∪ region p Z = (region p Y)ᶜ by
    ext i
    have h : i ∈ region p Y → i ∉ region p Z := fun h ↦ Set.disjoint_left.mp yz h
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, Set.mem_univ]
    tauto)
  have e₆ := project_all (chop B (region p Y) (region p Z))
  unfold rankOn at abs
  omega

end GroupOptimization.GeneralDeltaIP.Wing

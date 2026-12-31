import GeneralDeltaChallenges.TraversalCuts
import GeneralDeltaIP.RepairChart.Results

/-! # Choosing vertex exceptions for one cut or two consecutive cuts -/

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Module Relations PairRepair
open scoped Classical

theorem chooseLoss : ChooseLoss := by
  intro V _ U D free
  have detect : sees U (Dᶜ ∪ Set.univ) :=
    fun x _ zero ↦ funext fun i ↦ zero i (.inr (Set.mem_univ i))
  obtain ⟨C, _, _, base⟩ := thinList U Dᶜ Set.univ free detect
  let B := Dᶜ ∪ C
  have dim : B.ncard = finrank (ZMod 2) U :=
    ((rankRules U B).2.1.mp base.2).symm.trans ((rankRules U B).1.mp base.1)
  refine ⟨Bᶜ, fun i hi ↦ by_contra fun h ↦ hi (.inl h), ?_, ?_⟩
  · rw [compl_compl]
    exact base.2
  rw [← dim, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

variable {E V : Type} [Fintype E] [Fintype V]

private theorem shrink (iff' : ResolveIff) (rank : ResolveRank)
    (a b : E → V) (X : Set E) (D : Set V) (w : ℕ) (small : orderCut a b X ≤ w)
    (h : resolves a b X Xᶜ D) :
    ∃ A ⊆ D, A.ncard ≤ w ∧ resolves a b X Xᶜ A := by
  obtain ⟨A, sub, free, dim⟩ := chooseLoss _ D ((iff' a b X Xᶜ D).mp h)
  have count := rank a b X
  exact ⟨A, sub, by omega, (iff' a b X Xᶜ A).mpr free⟩

theorem oneCut_of_rank (iff' : ResolveIff) (rank : ResolveRank) : OneCut := by
  intro E V _ _ a b X w small
  have h : resolves a b X Xᶜ Set.univ :=
    (iff' a b X Xᶜ _).mpr (fun _ ↦ ⟨0, Submodule.zero_mem _, by simp⟩)
  obtain ⟨D, _, pair⟩ := shrink iff' rank a b X _ w small h
  exact ⟨D, pair⟩

theorem bothCuts_of_rank (iff' : ResolveIff) (rank : ResolveRank) (next : ResolveNext) :
    BothCuts := by
  intro E V _ _ a b X e w first second
  obtain ⟨D, _, free, dim⟩ := chooseLoss (sumSpace a b (insert e X) Xᶜ) Set.univ
    (fun _ ↦ ⟨0, Submodule.zero_mem _, by simp⟩)
  have joint := (iff' a b (insert e X) Xᶜ D).mpr free
  have bound := next a b X e
  refine ⟨D, by omega, joint, shrink iff' rank a b X D w first ?_,
    shrink iff' rank a b (insert e X) D w second ?_⟩
  · intro z
    obtain ⟨x, hx, y, hy, eq⟩ := joint z
    exact ⟨x, fun i hi ↦ hx i (Set.mem_insert_of_mem e hi), y, hy, eq⟩
  intro z
  obtain ⟨x, hx, y, hy, eq⟩ := joint z
  exact ⟨x, hx, y, fun i hi ↦ hy i (fun h ↦ hi (Set.mem_insert_of_mem e h)), eq⟩

end GroupOptimization.GeneralDeltaIP.Traversal

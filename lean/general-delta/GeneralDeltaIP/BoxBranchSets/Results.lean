import GeneralDeltaChallenges.BoxBranch
import GeneralDeltaIP.GridRead.Results

/-! # Reading the differences between connected branch sets -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Relations Function Grid
open scoped Classical

theorem branchMinor : BranchMinor := by
  intro E V I J a z s t A distinct separate inhabited tied bridge
  unfold Bridge at bridge
  choose l ends using bridge
  choose v inside using inhabited
  let P : Set E := {e | ∃ j, a e ∈ A j ∧ z e ∈ A j}
  have inj : Injective l := by
    intro i j eq
    apply distinct.2
    have h := ends i
    rw [eq] at h
    rcases h with ⟨u,w⟩|⟨u,w⟩ <;> rcases ends j with ⟨b,c⟩|⟨b,c⟩
    · exact .inl ⟨separate _ _ _ u b,separate _ _ _ w c⟩
    · exact .inr ⟨separate _ _ _ u b,separate _ _ _ w c⟩
    · exact .inr ⟨separate _ _ _ w c,separate _ _ _ u b⟩
    · exact .inl ⟨separate _ _ _ w c,separate _ _ _ u b⟩
  have off (i) : l i ∉ P := by
    rintro ⟨j,b,c⟩
    apply distinct.1
    rcases ends i with ⟨u,w⟩|⟨u,w⟩
    · exact (separate _ _ _ u b).trans (separate _ _ _ c w)
    · exact (separate _ _ _ w c).trans (separate _ _ _ b u)
  have evaluate (x : Bits V) (y : Bits J) (eq : ∀ j, ∀ u ∈ A j, x u = y j) :
      Clique.cuts a z x ∘ l = Clique.cuts s t y := by
    funext i
    change x (a (l i)) + x (z (l i)) = y (s i) + y (t i)
    rcases ends i with ⟨u,w⟩|⟨u,w⟩
    · rw [eq _ _ u,eq _ _ w]
    · rw [eq _ _ u,eq _ _ w,add_comm]
  refine (readMinor _ _).mpr ⟨P,l,inj,off,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,zero,rfl⟩
    refine ⟨x ∘ v,(evaluate x (x ∘ v) ?_).symm⟩
    intro j u hu
    refine tied j x ?_ _ hu _ (inside j)
    intro e b c
    have h : x (a e) + x (z e) = 0 := zero e ⟨j,b,c⟩
    exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)
  rintro ⟨y,rfl⟩
  let x : Bits V := fun u ↦ if h : ∃ j, u ∈ A j then y h.choose else 0
  have eq (j) (u) (hu : u ∈ A j) : x u = y j := by
    have h : ∃ k, u ∈ A k := ⟨j,hu⟩
    exact (dite_eq_left h).trans (congrArg y (separate _ _ _ h.choose_spec hu))
  refine ⟨_,⟨x,rfl⟩,?_,evaluate x y eq⟩
  rintro e ⟨j,b,c⟩
  change x (a e) + x (z e) = 0
  rw [eq _ _ b,eq _ _ c,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.BoxGrid

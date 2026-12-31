import GeneralDeltaIP.SetPacking.Results

/-! # Hitting a family of bounded sets with a packing limit

Reserve one member and recurse on sets disjoint from it. The reserved
member hits every set excluded from the recursion. Even an empty
member would consume one unit of the packing limit, since repetitions
are allowed whenever disjoint.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.MarkedTypes

open Finset

variable {V : Type} [DecidableEq V] {b m : ℕ}

theorem cover {P : Finset V → Prop} (size : ∀ S, P S → S.card ≤ b)
    (lim : Limit P m) :
    ∃ C : Finset V, C.card ≤ m * b ∧ ∀ S, P S → ∃ v ∈ C, v ∈ S := by
  induction m generalizing P with
  | zero =>
    refine ⟨∅, by simp, fun S hS ↦ ?_⟩
    have le := lim 1 (fun _ ↦ S) (fun _ ↦ hS) (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ m ih =>
    by_cases some : ∃ S, P S
    · obtain ⟨S, hS⟩ := some
      obtain ⟨C, small, hit⟩ := ih (fun A h ↦ size A h.1) (lim.beside hS)
      refine ⟨C ∪ S, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add small (size S hS))
      intro A hA
      by_cases disj : Disjoint S A
      · obtain ⟨v, hv, ha⟩ := hit A ⟨hA, disj⟩
        exact ⟨v, mem_union_left _ hv, ha⟩
      obtain ⟨v, hv, ha⟩ := not_disjoint_iff.mp disj
      exact ⟨v, mem_union_right _ hv, ha⟩
    exact ⟨∅, by simp, fun S hS ↦ (some ⟨S, hS⟩).elim⟩

end GroupOptimization.GeneralDeltaIP.Packing.MarkedTypes

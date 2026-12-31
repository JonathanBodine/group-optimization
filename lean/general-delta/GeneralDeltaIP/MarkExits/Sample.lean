import GeneralDeltaChallenges.MarkExits
import GeneralDeltaIP.MarkThin.Results

/-! # Votes and width of a sample of pieces -/

namespace GroupOptimization.GeneralDeltaIP.Mark.ExitSelection

open Finset
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {e : C → Fin 3 → ι} {s d : ℕ}
    {Y : Set ι} {L : C → Set ι} {F A : Finset C}

theorem sample_insert (Y : Set ι) (L : C → Set ι) (A : Finset C) (c : C) :
    sample Y L (insert c A) = sample Y L A ∪ L c := by
  ext i
  simp [sample,or_comm,or_left_comm]

theorem subset_sample (Y : Set ι) (L : C → Set ι) (A : Finset C) : Y ⊆ sample Y L A :=
  Set.subset_union_left

variable [Fintype C]

theorem sample_votes (pool : Pool G e s d Y F L) (sub : A ⊆ F) :
    Clean e univ (sample Y L A) ∧ side e univ (sample Y L A) = side e univ Y ∪ A := by
  induction A using Finset.induction_on with
  | empty => simp [sample,pool.clean]
  | @insert c A hc ih =>
    have mem := pool.pieces c (sub (mem_insert_self ..))
    obtain ⟨clean,votes⟩ := ih ((subset_insert _ _).trans sub)
    rw [sample_insert]
    obtain ⟨ok,eq⟩ := Thinning.clean_union clean mem.1
    refine ⟨ok,?_⟩
    rw [eq,votes,mem.2.1]
    ext; simp

theorem sample_card (pool : Pool G e s d Y F L) (sub : A ⊆ F) :
    (side e univ (sample Y L A)).card ≤ allowance s + A.card := by
  rw [(sample_votes pool sub).2]
  exact (card_union_le _ _).trans (Nat.add_le_add_right pool.small _)

theorem sample_lower (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (sub : A ⊆ F) (size : A.card ≤ s) :
    width G Y + d * A.card ≤ width G (sample Y L A) := by
  obtain ⟨clean,eq⟩ := sample_votes pool sub
  have small : minority e (sample Y L A) := by
    unfold minority
    have := sample_card pool sub
    omega
  apply pool.protect _ (subset_sample _ _ _) clean small _ size
  rw [eq]
  exact card_le_card (subset_inter sub subset_union_right)

end GroupOptimization.GeneralDeltaIP.Mark.ExitSelection

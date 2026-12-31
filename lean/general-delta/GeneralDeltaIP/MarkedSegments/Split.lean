import GeneralDeltaChallenges.Segments

/-! # Splitting a list at marked positions

Cut at the first mark, then at the last mark needed in the current
interval. This leaves all further marks available to the next interval.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MarkedSegments

open Finset
open scoped Classical

variable {V : Type} {A : Finset V} {M : List (State V)} {n : ℕ}

noncomputable def marks (A : Finset V) (M : List (State V)) :=
  M.filter fun x ↦ decide (x.1 ∈ A)

theorem mem_marks {x : State V} : x ∈ marks A M ↔ x ∈ M ∧ x.1 ∈ A := by simp [marks]

theorem length_marks (sub : A ⊆ used M) : A.card ≤ (marks A M).length := by
  have incl : A ⊆ (marks A M).toFinset.image Prod.fst := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hv))
    exact mem_image.mpr ⟨x, List.mem_toFinset.mpr (mem_marks.mpr ⟨hx, hv⟩), rfl⟩
  exact (card_le_card incl).trans (card_image_le.trans (List.toFinset_card_le _))

private theorem first (pos : 0 < (marks A M).length) :
    ∃ U x W, M = U ++ x :: W ∧ x.1 ∈ A ∧
      (marks A M).length = (marks A W).length + 1 := by
  induction M with
  | nil => simp [marks] at pos
  | cons y M ih =>
    by_cases hit : y.1 ∈ A
    · exact ⟨[], y, M, rfl, hit, by simp [marks, hit]⟩
    have eq : marks A (y :: M) = marks A M := by simp [marks, hit]
    rw [eq] at pos
    obtain ⟨U, x, W, split, hx, len⟩ := ih pos
    exact ⟨y :: U, x, W, by rw [split]; rfl, hx, eq ▸ len⟩

structure Block (A : Finset V) (n : ℕ) (L : List (State V)) : Prop where
  ne : L ≠ []
  start : (L.head ne).1 ∈ A
  stop : (L.getLast ne).1 ∈ A
  many : n ≤ (marks A L).length

theorem split (pos : 0 < n) (enough : n ≤ (marks A M).length) :
    ∃ U L W, M = U ++ L ++ W ∧ Block A n L ∧
      (marks A M).length = (marks A W).length + n := by
  induction n generalizing M with
  | zero => omega
  | succ n ih =>
    obtain ⟨U, x, W, eq, hx, len⟩ := first (pos.trans_le enough)
    by_cases hn : n = 0
    · subst n
      exact ⟨U, [x], W, by simp [eq], ⟨by simp, hx, hx, by simp [marks, hx]⟩, len⟩
    obtain ⟨P, K, T, split, block, count⟩ := ih (M := W) (by omega) (by omega)
    refine ⟨U, x :: (P ++ K), T, by simp [eq, split], ⟨by simp, hx, ?_, ?_⟩, by omega⟩
    · have ne : P ++ K ≠ [] := by simp [block.ne]
      simpa [List.getLast_cons ne, List.getLast_append_of_ne_nil _ block.ne] using block.stop
    have h := block.many
    simp [marks, hx] at h ⊢
    omega

end GroupOptimization.GeneralDeltaIP.Flow.MarkedSegments

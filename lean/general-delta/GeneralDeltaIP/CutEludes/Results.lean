import GeneralDeltaChallenges.RobustMarks

/-! # Cutting a list at the first prefix of sufficient order

While a prefix can be hit by at most d sites, one more site hits
all the newly touched sets. At the first crossing this leaves the
tail able to avoid any further k sites.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

variable {V : Type} {B : Finset (Finset (State V))} {L U : List (State V)} {d k : ℕ}

private theorem tail_eludes {x : State V} (small : ¬ Eludes (touched B U) d)
    (h : Eludes (touched B (U ++ x :: L)) (d+1+k)) : Eludes (touched B L) k := by
  classical
  unfold Eludes at small
  push Not at small
  obtain ⟨X, size, hit⟩ := small
  intro Y bound
  have card : (insert x.1 X ∪ Y).card ≤ d+1+k :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_insert_le _ _).trans (Nat.add_le_add_right size 1)) bound)
  obtain ⟨S, mem, dis⟩ := h _ card
  obtain ⟨inB, y, hy, inside⟩ := mem_filter.mp mem
  obtain ⟨left, right⟩ := disjoint_union_right.mp dis
  rcases List.mem_append.mp hy with pre | suf
  · exact (hit S (mem_filter.mpr ⟨inB, y, pre, inside⟩)
      (left.mono_right (subset_insert _ _))).elim
  rcases List.mem_cons.mp suf with rfl | rest
  · exact (disjoint_left.mp left (mem_image_of_mem Prod.fst inside)
      (mem_insert_self _ _)).elim
  exact ⟨S, mem_filter.mpr ⟨inB, y, rest, inside⟩, right⟩

private theorem extend_prefix (small : ¬ Eludes (touched B U) d)
    (h : Eludes (touched B (U ++ L)) (d+1+k)) :
    ∃ A W, U ++ L = A ++ W ∧ Eludes (touched B A) d ∧ Eludes (touched B W) k := by
  induction L generalizing U with
  | nil =>
    rw [List.append_nil] at h
    exact (small fun X size ↦ h X (by omega)).elim
  | cons x L ih =>
    by_cases done : Eludes (touched B (U ++ [x])) d
    · exact ⟨U ++ [x], L, by simp, done, tail_eludes small h⟩
    simpa only [List.append_assoc, List.singleton_append] using
      ih (U := U ++ [x]) done (by simpa using h)

theorem cut_eludes (h : Eludes (touched B L) (d+1+k)) :
    ∃ U W, L = U ++ W ∧ Eludes (touched B U) d ∧ Eludes (touched B W) k := by
  have start : ¬ Eludes (touched B []) d := by
    intro avoid
    obtain ⟨S, mem, _⟩ := avoid ∅ (by simp)
    simp [touched, Meets] at mem
  exact extend_prefix (L := L) start h

end GroupOptimization.GeneralDeltaIP.Flow

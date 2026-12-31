import GeneralDeltaIP.CutReduction.Residual

/-! # Uncrossing two residual offers

Comparable three-bit patterns keep the two offers in order. With
incomparable patterns, either the meet is empty or the join is full
on the three positions. This constant pattern receives the zero offer,
and the other receives the sum.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]

private theorem extremes (A B : Finset (Fin 3)) (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) :
    A ∩ B = ∅ ∨ A ∪ B = univ := by
  have first : (A ∩ B).card < A.card :=
    card_lt_card ⟨inter_subset_left, fun h ↦ ab (h.trans inter_subset_right)⟩
  have second : A.card < (A ∪ B).card :=
    card_lt_card ⟨subset_union_left, fun h ↦ ba (subset_union_right.trans h)⟩
  by_cases empty : A ∩ B = ∅
  · exact Or.inl empty
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  right
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, Fintype.card_fin]
  omega

variable {T : TransferTable G} {c : Fin 3 → V} {X Y : Finset V} {a b : Tag G}

theorem uncross (ha : a ∈ offers T (trace c X)) (hb : b ∈ offers T (trace c Y)) :
    ∃ u ∈ offers T (trace c (X ∩ Y)), ∃ v ∈ offers T (trace c (X ∪ Y)), u + v = a + b := by
  have meet : trace c (X ∩ Y) = ∑ j ∈ picked c X ∩ picked c Y, basis j := by
    rw [read_sum, show picked c (X ∩ Y) = picked c X ∩ picked c Y by ext; simp]
  have join : trace c (X ∪ Y) = ∑ j ∈ picked c X ∪ picked c Y, basis j := by
    rw [read_sum, show picked c (X ∪ Y) = picked c X ∪ picked c Y by ext; simp]
  by_cases xy : picked c X ⊆ picked c Y
  · rw [meet, join, inter_eq_left.mpr xy, union_eq_right.mpr xy, ← read_sum, ← read_sum]
    exact ⟨a, ha, b, hb, rfl⟩
  by_cases yx : picked c Y ⊆ picked c X
  · rw [meet, join, inter_eq_right.mpr yx, union_eq_left.mpr yx, ← read_sum, ← read_sum]
    exact ⟨b, hb, a, ha, add_comm ..⟩
  have eq := modular c X Y
  rcases extremes _ _ xy yx with empty|full
  · rw [empty, sum_empty] at meet
    rw [meet, zero_add] at eq
    rw [meet, eq]
    exact ⟨0, offers_zero _, a + b, offers_add ha hb (eq ▸ tiny c (X ∪ Y)), zero_add _⟩
  rw [full, all_zero] at join
  rw [join, add_zero] at eq
  rw [join, eq]
  exact ⟨a + b, offers_add ha hb (eq ▸ tiny c (X ∩ Y)), 0, offers_zero _, add_zero _⟩

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction

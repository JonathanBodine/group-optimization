import GroupOptimization.EP.CharacterCut

namespace GroupOptimization.Wall.BorderRank

open GainGraphs
open scoped Classical
open private independent_column_selection from GroupOptimization.EP.CharacterCut

/-- The linear algebra of Claim 7.B, independent of the variables used for the
graph. Choose the corner to cancel a column for each nontrivial character. -/
theorem rank_of_corner {G A B F : Type*} [AddCommGroup G] [Fintype G] [Field F]
    [Fintype A] [Fintype B] (L : AddChar G ℂ → Matrix A B F) (w : AddChar G ℂ → F)
    (hw : w 1 ≠ 0)
    (h : ∀ (i : Fin (Fintype.card G - 1) → A) (j : Fin (Fintype.card G - 1) → B)
      (C : Matrix (Fin (Fintype.card G - 1)) (Fin (Fintype.card G - 1)) F),
      (∑ χ : AddChar G ℂ, w χ * (C - (L χ).submatrix i j).det) = 0) :
    ∃ χ : AddChar G ℂ, χ ≠ 1 ∧ (L 1 - L χ).rank < Fintype.card G - 1 := by
  by_contra! bad
  let n := Fintype.card G - 1
  have size : Fintype.card {χ : AddChar G ℂ // χ ≠ 1} = n := by
    rw [Fintype.card_subtype_compl (· = 1), Fintype.card_subtype_eq, AddChar.card_eq]
  let e := (Fintype.equivFinOfCardEq size).symm
  obtain ⟨j,hj⟩ := independent_column_selection n (fun p ↦ L 1 - L (e p).val)
    (fun p ↦ bad _ (e p).property)
  let M : Matrix (Fin n) A F :=
    Matrix.of fun p ↦ (L 1 - L (e p).val).col (j p)
  have hr : M.rank = n :=
    (show LinearIndependent F M.row from hj).rank_matrix.trans (Fintype.card_fin n)
  obtain ⟨i,hi⟩ := independent_column_selection n (fun _ ↦ M) fun _ ↦ hr.ge
  let C := Matrix.of fun p t ↦ L (e t).val (i p) (j t)
  have kill (χ : AddChar G ℂ) (_ : χ ∈ Finset.univ) (hne : χ ≠ 1) :
      w χ * (C - (L χ).submatrix i j).det = 0 := by
    obtain ⟨t,he⟩ := e.surjective ⟨χ,hne⟩
    have hz : (C - (L χ).submatrix i j).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero t fun r ↦ by simp [C,he]
    rw [hz, mul_zero]
  have keep : (C - (L 1).submatrix i j).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    convert hi.neg using 1
    ext p t
    simp [Matrix.row,Matrix.col,C,M,Function.swap]
  have test := h i j C
  rw [Finset.sum_eq_single 1 kill (by simp)] at test
  exact (mul_ne_zero hw keep) test

end GroupOptimization.Wall.BorderRank

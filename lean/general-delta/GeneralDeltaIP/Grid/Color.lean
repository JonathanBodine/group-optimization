import GeneralDeltaChallenges.Grid

/-! # Common color on lines without mixed squares

On a row of unmixed squares, the first family of edges has constant
color by induction along the row. The second family is constant along
an unmixed column. Any such row and column agree at their intersection.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Grid

variable {n : ℕ} {S : Set (Edge n)} {i j : Fin n}

private theorem same_square {e f : Edge n} (h : ¬ Mixed S i j)
    (he : e ∈ sides i j) (hf : f ∈ sides i j) : e ∈ S ↔ f ∈ S := by
  constructor
  · intro hS
    by_contra hn
    exact h ⟨⟨e, he, hS⟩, f, hf, hn⟩
  · intro hS
    by_contra hn
    exact h ⟨⟨f, hf, hS⟩, e, he, hn⟩

theorem row_color (hi : i ∉ rows S) (b : Fin (n+1)) :
    Sum.inl (i, b) ∈ S ↔ Sum.inl (i, 0) ∈ S := by
  induction b using Fin.induction with
  | zero => rfl
  | succ j ih =>
    exact (same_square (i := i) (j := j) (fun h => hi ⟨j, h⟩)
      (by simp [sides]) (by simp [sides])).trans ih

theorem col_color (hj : j ∉ cols S) (a : Fin (n+1)) :
    Sum.inr (a, j) ∈ S ↔ Sum.inr (0, j) ∈ S := by
  induction a using Fin.induction with
  | zero => rfl
  | succ i ih =>
    exact (same_square (i := i) (j := j) (fun h => hj ⟨i, h⟩)
      (by simp [sides]) (by simp [sides])).trans ih

theorem common_color (hi : i ∉ rows S) (hj : j ∉ cols S) :
    Sum.inl (i, 0) ∈ S ↔ Sum.inr (0, j) ∈ S := by
  rw [← row_color hi j.castSucc, ← col_color hj i.castSucc]
  exact same_square (i := i) (j := j) (fun h => hi ⟨j, h⟩)
    (by simp [sides]) (by simp [sides])

end GroupOptimization.GeneralDeltaIP.Grid

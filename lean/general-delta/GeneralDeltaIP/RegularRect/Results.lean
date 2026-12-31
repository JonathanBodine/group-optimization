import GeneralDeltaChallenges.RegularCuts

/-! # The rank of a rectangle with all other positions zeroed -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem discardRows {I J L : Type} [Fintype J] [Finite I] [Finite L]
    (A : Matrix I J (ZMod 2)) (f : L → I)
    (h : ∀ i, A i ≠ 0 → ∃ l, f l = i) :
    (A.submatrix f id).rank = A.rank := by
  refine (rank_submatrix_le _ _ _).antisymm ?_
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  by_cases hz : A i = 0
  · change A i ∈ _
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨l,rfl⟩ := h i hz
  exact Submodule.subset_span ⟨l,rfl⟩

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

theorem rectangle : Rectangle := by
  intro n B S T
  let f := (Subtype.val : ↥S → Fin n)
  let g := (Subtype.val : ↥T → Fin n)
  let C := subrect B S T
  have r : (C.submatrix f id).rank = C.rank := by
    apply discardRows
    intro i hi
    by_cases hs : i ∈ S
    · exact ⟨⟨i,hs⟩,rfl⟩
    exact (hi (by ext; simp [C,subrect,hs])).elim
  have c : ((C.submatrix f id)ᵀ.submatrix g id).rank = (C.submatrix f id)ᵀ.rank := by
    apply discardRows
    intro j hj
    by_cases ht : j ∈ T
    · exact ⟨⟨j,ht⟩,rfl⟩
    exact (hj (by ext; simp [C,subrect,ht])).elim
  have eq : (C.submatrix f id)ᵀ.submatrix g id = (rect B S T)ᵀ := by
    ext i j
    simp [C,subrect,f,g,rect,i.property,j.property]
  rw [eq,rank_transpose,rank_transpose,r] at c
  exact c.symm

end GroupOptimization.GeneralDeltaIP.RecoverRegular

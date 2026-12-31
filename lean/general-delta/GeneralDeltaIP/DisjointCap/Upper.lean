import GeneralDeltaIP.DisjointCap.Minors
import GeneralDeltaIP.Kernels.Primitive
import GeneralDeltaIP.Sum.Basic

/-! # The product upper bound

Use a primitive presentation on each side so that the raw maximal
minors satisfy the respective caps. As in the binary block presentation
in Sum.Regular, the rows generate independent choices on the two sides.
-/

namespace GroupOptimization.GeneralDeltaIP.Cap.DisjointCap

open Matrix Module
open Binary (directSum joinWords mem_directSum directSum_eq_map_prod)

variable {ι κ : Type} {r s : ℕ}

private theorem block_rows (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ) :
    rowSpace (block A B) = directSum (rowSpace A) (rowSpace B) := by
  let F := Int.castRingHom ℚ
  let l := (joinWords ℚ ι κ).comp (LinearMap.inl _ _ _)
  let q := (joinWords ℚ ι κ).comp (LinearMap.inr _ _ _)
  have hl (i : Fin r) :
      ((block A B).map F).row (finSumFinEquiv (.inl i)) = l ((A.map F).row i) := by
    funext j
    cases j <;> simp [block,F,l,joinWords]
  have hq (i : Fin s) :
      ((block A B).map F).row (finSumFinEquiv (.inr i)) = q ((B.map F).row i) := by
    funext j
    cases j <;> simp [block,F,q,joinWords]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl j =>
      rw [hl]
      exact mem_directSum.mpr ⟨Submodule.subset_span ⟨j,rfl⟩,(rowSpace B).zero_mem⟩
    | inr j =>
      rw [hq]
      exact mem_directSum.mpr ⟨(rowSpace A).zero_mem,Submodule.subset_span ⟨j,rfl⟩⟩
  have hA : rowSpace A ≤ (rowSpace (block A B)).comap l :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨_,hl i⟩)
  have hB : rowSpace B ≤ (rowSpace (block A B)).comap q :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨_,hq i⟩)
  rw [directSum_eq_map_prod]
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  have he : (x,y) = (x,0) + (0,y) := by simp
  rw [he,map_add]
  exact (rowSpace (block A B)).add_mem (hA hx) (hB hy)

variable [Fintype ι] [Fintype κ]

theorem upper (U : Submodule ℚ (ι → ℚ)) (V : Submodule ℚ (κ → ℚ)) :
    rho (directSum U V) ≤ rho U * rho V := by
  obtain ⟨A,hA,_,ha⟩ := (rho_le_iff.mp (le_refl (rho U))).exists_primitive
  obtain ⟨B,hB,_,hb⟩ := (rho_le_iff.mp (le_refl (rho V))).exists_primitive
  have rows : rowSpace (block A B) = directSum U V := by
    rw [block_rows, hA.2, hB.2]
  apply rho_le_iff.mpr
  refine ⟨_,block A B,⟨?_,rows⟩,fun f ↦ (Nat.div_le_self _ _).trans (block_bound ha hb f)⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  change _ = finrank ℚ (rowSpace (block A B))
  rw [rows,Binary.finrank_directSum]

end GroupOptimization.GeneralDeltaIP.Cap.DisjointCap

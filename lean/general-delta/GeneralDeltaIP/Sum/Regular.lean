import GeneralDeltaIP.Sum.Basic
import GroupOptimization.TU.Basic

/-! # Regularity of direct sums and parallel extensions

The block diagonal TU theorem is from Paper II. The remaining step in
3c3fa9d82f1120de(1) is identifying the binary span of its rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Matrix Replication

variable {ι κ : Type} {r s : ℕ}

/-- Reindex the block rows so they can serve as a regularity witness. -/
theorem rowSpace_blockDiagonal (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ) :
    rowSpace ((fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id) =
      directSum (rowSpace A) (rowSpace B) := by
  let T := (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id
  let F := Int.castRingHom (ZMod 2)
  let l := (joinWords (ZMod 2) ι κ).comp (LinearMap.inl _ _ _)
  let q := (joinWords (ZMod 2) ι κ).comp (LinearMap.inr _ _ _)
  have hl (i : Fin r) :
      (T.map F).row (finSumFinEquiv (.inl i)) = l ((A.map F).row i) := by
    funext j
    cases j <;> simp [T,F,l,joinWords]
  have hq (i : Fin s) :
      (T.map F).row (finSumFinEquiv (.inr i)) = q ((B.map F).row i) := by
    funext j
    cases j <;> simp [T,F,q,joinWords]
  change rowSpace T = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (T.map F).row i ∈ _
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl j =>
      rw [hl]
      exact mem_directSum.mpr ⟨Submodule.subset_span ⟨j,rfl⟩,(rowSpace B).zero_mem⟩
    | inr j =>
      rw [hq]
      exact mem_directSum.mpr ⟨(rowSpace A).zero_mem,Submodule.subset_span ⟨j,rfl⟩⟩
  · have hA : rowSpace A ≤ (rowSpace T).comap l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,hl i⟩
    have hB : rowSpace B ≤ (rowSpace T).comap q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,hq i⟩
    rw [directSum_eq_map_prod]
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have he : (x,y) = (x,0) + (0,y) := by simp
    rw [he,map_add]
    exact (rowSpace T).add_mem (hA hx) (hB hy)

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Regular.directSum (hU : Regular U) (hV : Regular V) :
    Regular (Binary.directSum U V) := by
  obtain ⟨r,A,hA,rfl⟩ := hU
  obtain ⟨s,B,hB,rfl⟩ := hV
  exact ⟨r+s,_,(Polyhedra.tu_block_diagonal hA hB).submatrix _ _,rowSpace_blockDiagonal A B⟩

theorem Regular.parallelExtension (h : Regular U) (i : ι) :
    Regular (Binary.parallelExtension U i) :=
  regular _ h

theorem Regular.cutSum {S : Set ι} {X : Submodule (ZMod 2) (S → ZMod 2)}
    {Y : Submodule (ZMod 2) (↥(Sᶜ) → ZMod 2)} (hX : Regular X) (hY : Regular Y) :
    Regular (Binary.cutSum S X Y) := by
  classical
  have h := hX.directSum hY
  rw [← copies_cutSum] at h
  have hinv : Function.RightInverse (Equiv.Set.sumCompl S).symm (Equiv.Set.sumCompl S) :=
    (Equiv.Set.sumCompl S).apply_symm_apply
  simpa only [copies_leftInverse _ hinv] using regular (Equiv.Set.sumCompl S).symm h

end GroupOptimization.GeneralDeltaIP.Binary

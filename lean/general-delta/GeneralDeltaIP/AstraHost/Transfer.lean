import GeneralDeltaIP.AstraHost.Retain

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Reading circuits from a stack with the protected directions -/

open TrimodularIP.Sites
open TrimodularIP.Toolkit (null_iff)

variable {n p k : ℕ} {M : Mat ℤ p n} {P : Mat ℤ k n} {t : Bool}

theorem full_rows (h : UnitColumns M) : LinearIndependent ℚ (overQ M).row := by
  obtain ⟨I,e⟩ := h
  apply (BinaryMatroids.independent_iff_square (overQ M)ᵀ).mpr
  refine ⟨I,?_⟩
  rw [← transpose_submatrix,det_transpose,cast_det_ne,e,det_one]
  simp

theorem protected_export (hk : k ≤ 2) (units : UnitColumns M)
    (h : (fromBlocks M 0 P (tri t k)).IsTotallyUnimodular) (z : Fin n → ℤ)
    (hz : Circuits.Circuit (Circuits.null M) z) : RepresentsDir (tri t k) (P *ᵥ z) := by
  have tu : M.IsTotallyUnimodular := h.submatrix Sum.inl Sum.inl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show z ≠ 0 by
    intro e
    exact hz.elementary.ne (by simp [e]))
  obtain ⟨I,ne,_,sub⟩ := (fundamental M tu).2 (full_rows units) _ hz j hj
  have u := unit_minor tu ne
  let D := P.submatrix id I * (M.submatrix id I)⁻¹
  let G := P - D * M
  have zero : G.submatrix id I = 0 := by
    change P.submatrix id I - (D * M).submatrix id I = _
    unfold D
    rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,submatrix_id_id,
      Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.mul_one,sub_self]
  have eq : P *ᵥ z = z j • G.col j := by
    have f : G *ᵥ z = P *ᵥ z := by
      unfold G
      rw [sub_mulVec,← mulVec_mulVec,null_iff.mp hz.elementary.mem,mulVec_zero,sub_zero]
    rw [← f]
    ext i
    rw [mulVec,dotProduct,Finset.sum_eq_single j]
    · exact mul_comm _ _
    · intro b _ g
      by_cases e : z b = 0
      · rw [e,mul_zero]
      obtain ⟨l,rfl⟩ := (sub e).resolve_left g
      rw [show G i (I l) = 0 from congrFun (congrFun zero i) l,zero_mul]
    simp
  have canonical : RepresentsDir (tri t k) (G.col j) := by
    let T := tri t k
    let B := M.fromCols (0 : Mat ℤ p (width k))
    let C := P.fromCols T
    have he : fromBlocks (M.submatrix id I) B (P.submatrix id I) C =
        (fromBlocks M 0 P T).submatrix id (Sum.elim (Sum.inl ∘ I) id) := by
      ext (i|i) (l|l)
      · rfl
      · cases l <;> rfl
      · rfl
      cases l <;> rfl
    have hac : TotallyUnimodular (fromBlocks (M.submatrix id I) B (P.submatrix id I) C) :=
      he.symm ▸ h.submatrix id (Sum.elim (Sum.inl ∘ I) id)
    have hat := tu_schur _ _ _ _ hac u
    have ht : (G.fromCols T).IsTotallyUnimodular := by
      have g : G.fromCols T = C - D * B := by
        unfold B
        rw [mul_fromCols,Matrix.mul_zero]
        ext i (l|l) <;> simp [C,G]
      rw [g]
      exact hat
    exact directions hk ht Sum.inr (t := t) rfl (.inl j)
  have a := abs_le.mp ((UnitSpace.of_null tu).unit _ hz j)
  change z j ≠ 0 at hj
  apply RepresentsDir.of_dir canonical
  rw [eq]
  rcases show z j = 1 ∨ z j = -1 by omega with e|e <;> simp [e,Dir]

end GroupOptimization.GeneralDeltaIP.Astra.Host

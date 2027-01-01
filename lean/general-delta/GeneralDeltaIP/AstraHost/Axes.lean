import GeneralDeltaIP.AstraHost.Build

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Reading a host in the new coordinates -/

open findingSeparation_aux_search

variable {m : ℕ}

namespace Shore

variable (S : Shore m)

theorem residuals : S.data.R * S.part S.Yᶜ = slots S.data.s * S.V := by
  have h : S.Y1 * S.part S.Yᶜ = mixed S.H S.Y := by
    unfold Y1 reduce Board.part
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Pivots.representingSeparation_aux_left]
    rfl
  change Replace.N S.cutChart * S.Y1 * S.part S.Yᶜ = _
  rw [Matrix.mul_assoc,h,Replace.mixed _ S.cut_tu]

theorem residuals' : S.data.proj * S.part S.Yᶜ = S.V := by
  rw [Data.proj,← mul_slots,Matrix.mul_assoc,S.residuals,← Matrix.mul_assoc]
  rw [slots_id (s := S.data.s) (Replace.sin S.cutChart S.cut_tu),Matrix.one_mul]

theorem lost_rows : S.data.Q * S.part S.Yᶜ = S.E := by
  change S.X1 * S.part S.Yᶜ = _
  unfold X1 Board.part
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Pivots.representingSeparation_aux_left]
  rfl

theorem lost_zero : S.data.Q * S.part S.Y = 0 := by
  change S.X1 * S.part S.Y = _
  rw [← S.retain,← Matrix.mul_assoc,S.xy,Matrix.zero_mul]

theorem kept_rows : S.data.R * S.part S.Y = Replace.N S.cutChart * S.D := by
  change Replace.N S.cutChart * S.Y1 * S.part S.Y = _
  rw [← S.retain,Matrix.mul_assoc,← Matrix.mul_assoc S.Y1,S.yy,Matrix.one_mul]

theorem retract : S.data.L * S.data.R * S.part S.Y = S.part S.Y := by
  rw [eq_sub_of_add_eq' S.total,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,S.lost_zero,
    Matrix.mul_zero,sub_zero]

theorem common_read : S.data.R * S.data.w = slots S.data.s := by
  rw [Data.w,← slots_mul,← Matrix.mul_assoc,S.invert.2.2.2,Matrix.one_mul]

theorem common_zero : S.data.Q * S.data.w = 0 := by
  rw [Data.w,← slots_mul,← Matrix.mul_assoc,S.invert.2.1,Matrix.zero_mul]

theorem common_read' : S.data.proj * S.data.w = 1 := by
  rw [Data.proj,← mul_slots,Matrix.mul_assoc,S.common_read]
  exact slots_id (Replace.sin _ S.cut_tu)

theorem closedX :
    S.data.xPlus = fromBlocks S.V (tri S.data.t S.k) S.E 0 := by
  rw [Data.xPlus,Data.mapX,Data.T,mul_fromCols,fromRows_mul,fromRows_mul,S.residuals',S.lost_rows,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,S.common_read',S.common_zero,Matrix.one_mul,Matrix.zero_mul]
  ext (i|i) (j|j) <;> rfl

theorem closedY :
    S.data.yPlus = Replace.N S.cutChart * (S.D.fromCols (S.U * tri S.data.t S.k)) := by
  rw [Data.yPlus,Data.T,mul_fromCols,S.kept_rows,S.w]
  rw [mul_fromCols,← Matrix.mul_assoc S.data.R]
  congr 1
  change Replace.N S.cutChart * S.Y1 * (S.Y0 * S.U) * _ = _
  rw [Matrix.mul_assoc (Replace.N _) S.Y1,← Matrix.mul_assoc S.Y1,S.yy,Matrix.one_mul,Matrix.mul_assoc]

theorem reconstruct :
    S.data.K * S.E + S.data.w * S.V = S.part S.Yᶜ := by
  rw [← S.lost_rows,Data.w,← slots_mul,Matrix.mul_assoc S.data.L,← S.residuals,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,S.total,Matrix.one_mul]

theorem privateX (i : Fin S.k) :
    ∃ z, S.data.K *ᵥ z = S.H.col (S.data.J i) - S.data.w.col i := by
  have h : S.V.submatrix id S.cutChart.I = 1 := Pivots.representingSeparation_aux_picked _ S.cut_tu
  have he := congrArg (fun M ↦ M.col (S.cutChart.I i)) S.reconstruct
  have hv : S.V.col (S.cutChart.I i) = (1 : Mat ℤ S.k S.k).col i := congrArg (·.col i) h
  refine ⟨S.E.col (S.cutChart.I i),?_⟩
  rw [eq_sub_iff_add_eq]
  rw [col_add,Pi.add_apply,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,hv,
    ← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,Matrix.mul_one,col_mul_eq_mulVec_col] at he
  exact he

theorem det : ∃ e : (Fin S.data.a ⊕ Fin S.data.b) ≃ Fin S.d,
    IsUnit (S.data.basis.submatrix id e.symm).det := by
  let e : (Fin S.data.a ⊕ Fin S.data.b) ≃ Fin S.d :=
    finSumFinEquiv.trans (finCongr S.full)
  refine ⟨e,isUnit_det_of_right_inverse (B := (S.data.Q.fromRows S.data.R).submatrix e.symm id) ?_⟩
  rw [Matrix.submatrix_mul_equiv,Data.basis,fromCols_mul_fromRows,S.total,submatrix_id_id]

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host

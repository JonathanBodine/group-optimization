import GeneralDeltaIP.AstraHost.Axes

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Adjoining the same triangle on both sides -/

open findingSeparation_aux_search

variable {p n k m : ℕ}

theorem tri_col (hk : k ≤ 2) (t : Bool) (i : Fin k) :
    (tri t k).col (tip hk i) = (1 : Mat ℤ k k).col i := congrArg (·.col i) (tri_units hk t)

theorem tu_append {A : Mat ℤ p n} {B : Mat ℤ p k}
    (h : (findingSeparation_aux_search.append A B).IsTotallyUnimodular) :
    (A.fromCols B).IsTotallyUnimodular := by
  have e : A.fromCols B = (findingSeparation_aux_search.append A B).submatrix id finSumFinEquiv := by
    ext i (j|j) <;> simp [findingSeparation_aux_search.append]
  rw [e]
  exact h.submatrix _ _

theorem unorder {X : Finset (Fin n)} (A : Matrix (Fin p) ↥X ℤ) (U : Mat ℤ p k)
    (h : ((A.submatrix id (findingSeparation_aux_search.order X)).fromCols U).IsTotallyUnimodular) :
    (A.fromCols U).IsTotallyUnimodular := by
  let e := findingSeparation_aux_search.order X
  have f : A.fromCols U = ((A.submatrix id e).fromCols U).submatrix id (Sum.map e.symm id) := by
    ext i (j|j) <;> simp
  rw [f]
  exact h.submatrix _ _

namespace Shore

variable (S : Shore m)

theorem left : (S.D.fromCols (fresh S.U S.color)).IsTotallyUnimodular :=
  tu_append (representingSeparation_aux_preferred_tu
    (representingSeparation_aux_orientation S.tu S.early S.split S.small S.cutChart))

theorem xtu : S.data.xPlus.IsTotallyUnimodular := by
  let B := blocks S.Y S.tu
  let e := findingSeparation_aux_search.order S.Yᶜ
  have hl : (B.D.fromCols (fresh S.U S.color)).IsTotallyUnimodular :=
    unorder B.D _ S.left
  have h := right_tu B (findingSeparation_aux_ground _) S.early S.split S.small S.U
    (S.V.submatrix id e.symm) S.cutChart.basis.row (S.cutChart.basis.invert S.cut_tu)
    (representingSeparation_aux_coordinates S.tu S.cutChart) S.color hl
  rw [S.closedX]
  have he : fromBlocks S.V (tri S.data.t S.k) S.E 0 =
      (fromBlocks (S.V.submatrix id e.symm) (tri S.data.t S.k) B.E 0).submatrix id
        (Sum.map e id) := by
    ext (i|i) (j|j)
    · change S.V i j = S.V i (e.symm (e j))
      rw [Equiv.symm_apply_apply]
    · rfl
    · rfl
    rfl
  rw [he]
  exact h.submatrix _ _

theorem old_units (i : Fin S.b) : ∃ j, S.D.col j = (1 : Mat ℤ S.b S.b).col i := by
  let B := blocks S.Y S.tu
  let e := findingSeparation_aux_search.order S.Y
  have eq : S.D = B.D.submatrix id e := rfl
  refine ⟨e.symm (B.xBasis i),?_⟩
  rw [eq]
  ext l
  change B.D l (e (e.symm (B.xBasis i))) = _
  rw [Equiv.apply_symm_apply]
  exact congrFun (congrFun B.d_units l) i

theorem y_good : S.data.yPlus.IsTotallyUnimodular ∧
    ∃ I : Fin S.b → (Fin S.Y.card ⊕ Fin (width S.k)), S.data.yPlus.submatrix id I = 1 := by
  rw [S.closedY]
  apply change_pivot _ (Replace.C S.cutChart) _ (left_tu S.small S.left)
    (Replace.inverse S.cutChart S.cut_tu)
  intro i
  by_cases h : i ∈ Set.range (Replace.s S.cutChart)
  · obtain ⟨j,rfl⟩ := h
    refine ⟨.inr (tip S.small j),?_⟩
    change (S.U * tri S.data.t S.k).col (tip S.small j) = _
    rw [col_mul_eq_mulVec_col,tri_col,← col_mul_eq_mulVec_col,Matrix.mul_one]
    have e := Replace.rewires S.cutChart S.cut_tu
    rw [Replace.E,slots_mul] at e
    exact congrArg (·.col j) e.symm
  obtain ⟨j,hj⟩ := S.old_units i
  exact ⟨.inl j,hj.trans (Replace.unchanged S.cutChart h).symm⟩

theorem xunits : ∃ I : (Fin S.k ⊕ Fin S.a) → (Fin S.Yᶜ.card ⊕ Fin (width S.k)),
    S.data.xPlus.submatrix id I = 1 := by
  suffices h : ∀ j, ∃ i, S.data.xPlus.col i = (1 : Matrix (Fin S.k ⊕ Fin S.a) (Fin S.k ⊕ Fin S.a) ℤ).col j by
    choose f hf using h
    exact ⟨f,by ext l i; exact congrFun (hf i) l⟩
  rintro (i|i)
  · refine ⟨.inr (tip S.small i),?_⟩
    rw [S.closedX]
    ext (j|j)
    · exact congrFun (tri_col S.small S.data.t i) j |>.trans (by simp [Matrix.one_apply])
    simp
  let e := findingSeparation_aux_search.order S.Yᶜ
  let j := e.symm ⟨_,S.xsel i⟩
  have h : (S.part S.Yᶜ).col j = S.data.K.col i := by
    ext l
    change S.H l (e j).val = S.H l (S.data.ix i)
    simp [j]
  have z : S.data.proj * S.data.K = 0 := by
    rw [Data.proj,← mul_slots,Matrix.mul_assoc,S.invert.2.2.1,Matrix.mul_zero]
  refine ⟨.inl j,?_⟩
  change (S.data.mapX * (S.part S.Yᶜ)).col j = _
  rw [col_mul_eq_mulVec_col,h,← col_mul_eq_mulVec_col,Data.mapX,fromRows_mul,z,S.invert.1]
  ext (l|l) <;> simp [Matrix.one_apply]

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host

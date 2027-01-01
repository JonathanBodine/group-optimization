import GeneralDeltaIP.AstraHost.Switch

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The private and common coordinates of a shore -/

open findingSeparation_aux_search

theorem mapZ {I J T : Type} [Fintype J] (A : Matrix I J ℤ) (B : Matrix J T ℤ) :
    overQ (A * B) = overQ A * overQ B := Matrix.map_mul ..

theorem rank_left {n p : ℕ} {A : Mat ℤ n p} {B : Mat ℤ p n} (h : B * A = 1) :
    (overQ A).rank = p := by
  have e := rank_mul_le_right (overQ B) (overQ A)
  rw [← mapZ,h] at e
  simp [overQ] at e
  exact le_antisymm ((rank_le_card_width _).trans_eq (Fintype.card_fin _)) e

theorem sub_rk {n p d : ℕ} {A : Mat ℤ d n} {I : Fin p → Fin n} {X : Finset (Fin n)}
    (h : ∀ i, I i ∈ X) : (overQ (A.submatrix id I)).rank ≤ rk (overQ A) X := by
  rw [rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨I i,h i,rfl⟩

namespace Shore

variable {m : ℕ} (S : Shore m)

abbrev kept := top S.H S.Y
abbrev lost := S.keptᶜ
abbrev a := S.lost.card
abbrev b := S.kept.card
abbrev above := S.kept.orderEmbOfFin rfl
abbrev below := S.lost.orderEmbOfFin rfl
abbrev main := frame S.H S.Y
abbrev cutChart := factors S.tu S.split
abbrev D := old S.H S.Y
abbrev U := Pivots.basis S.cutChart
abbrev V := Pivots.normalized S.cutChart
abbrev E := (table S.H S.Y).submatrix S.below (S.Yᶜ.orderEmbOfFin rfl)
abbrev X0 := (Pivots.basis S.main).submatrix id S.below
abbrev X1 := (Pivots.project S.main).submatrix S.below id
abbrev Y0 := lift S.H S.Y
abbrev Y1 := reduce S.H S.Y
abbrev color := preferred S.D S.U

abbrev data : Data S where
  a := S.a
  b := S.b
  ix := S.main.I ∘ S.below
  iy := S.main.I ∘ S.above
  J := S.Yᶜ.orderEmbOfFin rfl ∘ S.cutChart.I
  s := S.cutChart.basis.row
  K := S.X0
  L := S.Y0 * Replace.C S.cutChart
  Q := S.X1
  R := Replace.N S.cutChart * S.Y1
  t := relative S.color

theorem cut_tu : (mixed S.H S.Y).IsTotallyUnimodular := representingSeparation_aux_mixed_tu _ S.tu

theorem xsel (i : Fin S.a) : S.data.ix i ∈ S.Yᶜ := by
  change S.main.I (S.below i) ∈ S.Yᶜ
  simpa [lost,kept,top,main,below] using S.lost.orderEmbOfFin_mem rfl i

theorem ysel (i : Fin S.b) : S.data.iy i ∈ S.Y := (Finset.mem_filter.mp (S.kept.orderEmbOfFin_mem rfl i)).2

theorem full : S.a + S.b = S.d := by
  have h := S.kept.card_add_card_compl
  rw [Fintype.card_fin] at h
  exact (Nat.add_comm _ _).trans (h.trans S.toBoard.rank)

theorem xx : S.X1 * S.X0 = 1 := by
  unfold X0 X1
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,representingSeparation_aux_pivots_inverse S.tu]
  exact submatrix_one _ S.below.injective

theorem yy : S.Y1 * S.Y0 = 1 := representingSeparation_aux_reduce_lift _ S.tu

theorem xy : S.X1 * S.Y0 = 0 := by
  unfold X1 Y0 lift
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,representingSeparation_aux_pivots_inverse S.tu]
  ext i j
  have h : S.below i ≠ S.above j := fun e ↦
    Finset.mem_compl.mp (S.xsel i) (show S.main.I (S.below i) ∈ S.Y by rw [e]; exact S.ysel j)
  exact ite_eq_right h

theorem yx : S.Y1 * S.X0 = 0 := by
  unfold X0 Y1 reduce
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,representingSeparation_aux_pivots_inverse S.tu]
  ext i j
  have h : S.above i ≠ S.below j := fun e ↦
    Finset.mem_compl.mp (S.xsel j) (show S.main.I (S.below j) ∈ S.Y by rw [← e]; exact S.ysel i)
  exact ite_eq_right h

theorem pivot_total : S.X0 * S.X1 + S.Y0 * S.Y1 = 1 := by
  have whole : Pivots.basis S.main * Pivots.project S.main = 1 := by
    obtain ⟨I,hI⟩ := S.units
    have e : Pivots.basis S.main * Pivots.project S.main * S.H = S.H := by
      rw [Matrix.mul_assoc,Pivots.representingSeparation_aux_left,Pivots.representingSeparation_aux_reconstruct _ S.tu]
    have f := congrArg (fun M ↦ M.submatrix id I) e
    rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hI,submatrix_id_id,Matrix.mul_one] at f
    exact f
  ext i j
  let f (z) := Pivots.basis S.main i z * Pivots.project S.main z j
  change (∑ l, f (S.below l)) + (∑ l, f (S.above l)) = _
  rw [representingSeparation_aux_order_sum S.lost f,representingSeparation_aux_order_sum S.kept f,
    add_comm,Finset.sum_add_sum_compl]
  exact congrFun (congrFun whole i) j

theorem invert : S.data.Q * S.data.K = 1 ∧ S.data.Q * S.data.L = 0 ∧
    S.data.R * S.data.K = 0 ∧ S.data.R * S.data.L = 1 := by
  refine ⟨S.xx,?_,?_,?_⟩
  · change S.X1 * (S.Y0 * Replace.C S.cutChart) = 0
    rw [← Matrix.mul_assoc,S.xy,Matrix.zero_mul]
  · change Replace.N S.cutChart * S.Y1 * S.X0 = 0
    rw [Matrix.mul_assoc,S.yx,Matrix.mul_zero]
  change Replace.N S.cutChart * S.Y1 * (S.Y0 * Replace.C S.cutChart) = 1
  rw [Matrix.mul_assoc,← Matrix.mul_assoc S.Y1,S.yy,Matrix.one_mul,Replace.inverse _ S.cut_tu]

theorem total : S.data.K * S.data.Q + S.data.L * S.data.R = 1 := by
  change S.X0 * S.X1 + S.Y0 * Replace.C S.cutChart * (Replace.N S.cutChart * S.Y1) = 1
  rw [Matrix.mul_assoc S.Y0,← Matrix.mul_assoc (Replace.C _),Replace.reverse _ S.cut_tu,
    Matrix.one_mul,S.pivot_total]

theorem w : S.data.w = S.Y0 * S.U := by
  change (S.Y0 * Replace.C S.cutChart).submatrix id (Replace.s S.cutChart) = _
  rw [← slots_mul,Matrix.mul_assoc,Replace.rewires _ S.cut_tu]

theorem keep {i : Fin S.b} (h : i ∉ Set.range S.data.s) :
    S.data.L.col i = S.H.col (S.data.iy i) := by
  change (S.Y0 * Replace.C S.cutChart).col i = S.Y0.col i
  rw [col_mul_eq_mulVec_col,Replace.unchanged _ h,← col_mul_eq_mulVec_col,Matrix.mul_one]

theorem retain : S.Y0 * S.D = S.part S.Y := representingSeparation_aux_lift_old _ S.tu

theorem ysize : S.b = rk (overQ S.H) S.Y := by
  apply le_antisymm
  · exact (rank_left S.yy).ge.trans (sub_rk (A := S.H) (I := S.data.iy) S.ysel)
  rw [rk_cols]
  change (overQ (S.part S.Y)).rank ≤ _
  rw [← S.retain,mapZ]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))

theorem xsize : S.a + S.k = rk (overQ S.H) S.Yᶜ := by
  have h := S.cut.2.2
  rw [Host.order,S.toBoard.rank,← S.ysize] at h
  have t := S.full
  have g := S.cut.2.1
  have y := S.cut.1
  rw [← S.ysize] at y
  have aux : S.a ≤ rk (overQ S.H) S.Yᶜ := by
    exact (rank_left S.xx).ge.trans (sub_rk (A := S.H) (I := S.data.ix) S.xsel)
  omega

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host

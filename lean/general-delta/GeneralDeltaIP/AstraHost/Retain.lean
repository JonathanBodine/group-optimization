import GeneralDeltaIP.AstraHost.Sides

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Simplification of the retained host and its anchors -/

variable {p q d m : ℕ}

theorem Board.w_inj (B : Board m) : Function.Injective B.W.col := by
  intro i j e
  by_contra ne
  obtain ⟨l,h⟩ := B.anchor i j ne
  rw [e,sub_self] at h
  exact (h.symm.nz (B.nz _)) rfl

theorem push_shape {A : Mat ℤ p 3} {R : Mat ℤ q p} {L : Mat ℤ p q}
    (h : Shape A) (e : L * (R * A) = A) : Shape (R * A) := by
  rcases h with ⟨h,g⟩|⟨a,b,c,s,u,t⟩
  · left
    rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,h,g,mulVec_zero]
    simp
  have back (i) : L *ᵥ (R * A).col i = A.col i := by rw [← col_mul_eq_mulVec_col,e]
  refine .inr ⟨fun z ↦ a ?_,fun z ↦ b ?_,fun z ↦ c ?_,s,u,?_⟩
  · rw [← back,z,mulVec_zero]
  · rw [← back,z,mulVec_zero]
  · rw [← back,← back 1]
    exact z.map L
  simp only [col_mul_eq_mulVec_col,t,mulVec_add,mulVec_smul]

namespace Stage

variable (S : Stage)

abbrev D := S.shore.data
abbrev X := S.C.part S.Yᶜ
abbrev A := cjoin (S.D.R * S.C.part S.Y) (S.D.R * S.D.T)
abbrev W := S.D.R * S.C.W

theorem fromY : S.A = S.D.yPlus.submatrix id finSumFinEquiv.symm := by
  rw [A,cjoin_eq,Data.yPlus,mul_fromCols]

theorem units : UnitColumns S.A := by
  obtain ⟨I,h⟩ := S.shore.y_good.2
  refine ⟨finSumFinEquiv ∘ I,?_⟩
  rw [S.fromY]
  ext i j
  simpa using congrFun (congrFun h i) j

theorem cnz (j : Fin (Clean.count S.A)) : (Clean.matrix S.A).col j ≠ 0 :=
  (Clean.mem _ _).1

theorem represent {v} (h : RepresentsDir S.D.yPlus v) :
    RepresentsDir (Clean.matrix S.A) v := by
  rcases h with e|⟨j,g⟩
  · exact .inl e
  by_cases z : v = 0
  · exact .inl z
  refine .inr (Clean.covered S.A z (j := finSumFinEquiv j) (g.trans (.inl ?_)))
  rw [S.fromY]
  ext
  simp

theorem present (j : Fin (Clean.count S.A)) : RepresentsDir S.D.yPlus ((Clean.matrix S.A).col j) := by
  obtain ⟨l,e⟩ := Clean.select S.A j S.units
  rw [e,S.fromY]
  exact .inr ⟨_,.inl rfl⟩

theorem shrink : Clean.count S.A ≤ S.C.n + 2 := by
  apply (Clean.size S.A S.units).trans
  have w : width S.k ≤ 3 := by
    have h := S.small
    generalize S.k = k at *
    interval_cases k <;> decide
  have ne : S.Yᶜ.Nonempty := by
    by_contra h
    have g := S.cut.2.1
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at g
    rw [rk,spanAt,Finset.coe_empty,Set.image_empty,Submodule.span_empty] at g
    simp at g
  have h := S.Y.card_add_card_compl
  rw [Fintype.card_fin] at h
  have := Finset.card_pos.mpr ne
  change S.Y.card + width S.k ≤ _
  omega

theorem no_anchor : S.D.Q * S.C.W = 0 := (holds_iff _).mp S.kept

theorem back : S.D.L * S.W = S.C.W := S.shore.readY S.no_anchor

theorem w_indep : LinearIndependent ℚ ((overQ S.W).col ∘ Fin.succ) := by
  have e : overQ S.D.L * overQ S.W = overQ S.C.W := by rw [← mapZ,S.back]
  exact LinearIndependent.of_comp (overQ S.D.L).mulVecLin
    (show LinearIndependent ℚ ((overQ S.D.L).mulVecLin ∘ ((overQ S.W).col ∘ Fin.succ)) by
      convert S.C.indep using 1
      ext i j
      exact congrFun (congrFun e j) i.succ)

theorem anchor (i j : Fin (S.m+1)) (ne : i ≠ j) :
    ∃ l, Dir (S.W.col i - S.W.col j) ((Clean.matrix S.A).col l) := by
  obtain ⟨l,e⟩ := S.C.anchor i j ne
  have z : S.D.Q *ᵥ (S.C.W.col i - S.C.W.col j) = 0 := by
    rw [mulVec_sub,← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,S.no_anchor]
    simp
  have h := S.represent (S.shore.repY (.inr ⟨l,e⟩) z)
  rw [mulVec_sub,← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col] at h
  rcases h with h|h
  · have f := congrArg (S.D.L *ᵥ ·) h
    change S.D.L *ᵥ (S.W.col i - S.W.col j) = S.D.L *ᵥ 0 at f
    rw [mulVec_sub,← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,S.back,mulVec_zero] at f
    exact (ne (S.C.toBoard.w_inj (sub_eq_zero.mp f))).elim
  exact h

def board : Board S.m where
  d := S.shore.b
  n := Clean.count S.A
  H := Clean.matrix S.A
  W := S.W
  large := S.C.large
  tu := Clean.tu _ S.units (by rw [S.fromY]; exact S.shore.y_good.1.submatrix _ _)
  units := Clean.units _
  nz := S.cnz
  distinct := Clean.distinct _
  root := by rw [W,col_mul_eq_mulVec_col,S.C.root,mulVec_zero]
  indep := S.w_indep
  anchor := S.anchor

end Stage

end GroupOptimization.GeneralDeltaIP.Astra.Host

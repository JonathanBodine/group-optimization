import GeneralDeltaIP.AstraHost.Markers

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Site indices, pivots and terminal assignments after absorption -/

namespace Stage

variable (S : Stage)

def loc (i : Fin S.shore.a) : Fin S.Yᶜ.card :=
  (findingSeparation_aux_search.order S.Yᶜ).symm ⟨_,S.shore.xsel i⟩

theorem locate (i : Fin S.shore.a) : S.Yᶜ.orderEmbOfFin rfl (S.loc i) = S.D.ix i := by
  change ((findingSeparation_aux_search.order S.Yᶜ) (S.loc i)).val = _
  simp [loc]

theorem unitX : S.X.submatrix id S.loc = S.D.K := by
  ext i j
  change S.C.H i (S.Yᶜ.orderEmbOfFin rfl (S.loc j)) = _
  rw [S.locate]
  rfl

abbrev first (j : Fin S.C.e) := Fin.castAdd S.Yᶜ.card j

abbrev fresh (j : Fin S.Yᶜ.card) := Fin.natAdd S.C.e j

def pivot : Fin (S.C.p + S.shore.a) → Fin (S.C.e + S.Yᶜ.card) :=
  Fin.addCases (S.first ∘ S.C.I) (S.fresh ∘ S.loc)

def star : Fin (S.C.t+1) := Fin.natAdd S.C.t (0 : Fin 1)

def label (u : Fin S.C.t) : Fin (S.C.t+1) :=
  if S.keep u then Fin.castAdd 1 u else S.star

def owner : Fin (S.C.e + S.Yᶜ.card) → Fin (S.C.t+1) :=
  Fin.addCases (S.label ∘ S.C.owner) (fun _ ↦ S.star)

def tag (u : Fin S.C.t) := if S.keep u then S.D.R * S.C.T u else 0

def T : Fin (S.C.t+1) → Mat ℤ S.shore.b 3 :=
  Fin.addCases S.tag (fun _ ↦ S.merged)

abbrev next : Config S.m where
  toBoard := S.board
  e := S.C.e + S.Yᶜ.card
  p := S.C.p + S.shore.a
  t := S.C.t+1
  M := S.M
  P := S.P
  I := S.pivot
  owner := S.owner
  T := S.T

theorem qunit : (S.D.Q * S.X).submatrix id S.loc = 1 := by
  rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,S.unitX,submatrix_id_id]
  exact S.shore.invert.1

theorem qzero : (S.D.Q * S.C.P).submatrix id S.C.I = 0 := by
  rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,S.valid.clear,Matrix.mul_zero]

theorem munit : S.M.submatrix id S.pivot = 1 := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [M,grid,pivot,first,fresh,Matrix.one_apply]
  · exact congrFun (congrFun S.valid.units _ ) _ |>.trans (Matrix.one_apply ..)
  · simp [Fin.ext_iff]; omega
  · rename_i i j
    rw [ite_eq_right (by simp [Fin.ext_iff]; omega)]
    exact congrFun (congrFun S.qzero i) j
  exact congrFun (congrFun S.qunit _) _ |>.trans (Matrix.one_apply ..)

theorem clear : S.P.submatrix id S.pivot = 0 := by
  have e : (cjoin S.C.P S.X).submatrix id S.pivot = cjoin (S.C.P.submatrix id S.C.I) S.D.K := by
    ext i j
    induction j using Fin.addCases with
    | left j => simp [pivot,first]
    | right j =>
      simp [pivot,fresh]
      exact congrFun (congrFun S.unitX i) j
  rw [P,Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,e,S.valid.clear,submatrix_id_id]
  rw [cjoin_eq]
  have g : S.D.R * ((0 : Mat ℤ S.C.d S.C.p).fromCols S.D.K) = 0 := by
    rw [mul_fromCols,Matrix.mul_zero,S.shore.invert.2.2.1]
    ext i (j|j) <;> rfl
  exact congrArg (fun A ↦ A.submatrix id finSumFinEquiv.symm) g

theorem locality (i j) (h : S.owner (S.pivot i) ≠ S.owner j) : S.M i j = 0 := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [owner,pivot,first,fresh,M,grid] at h ⊢
  · exact S.valid.localRows _ _ (fun e ↦ h (congrArg S.label e))
  rename_i i j
  have keep : S.survives j := by
    by_contra e
    exact h (by simp [label,show ¬ S.keep (S.C.owner j) from e])
  exact congrFun (S.keep_zero keep) i

theorem triangle (u) : Shape (S.T u) := by
  induction u using Fin.addCases with
  | left u =>
    simp only [T,Fin.addCases_left,tag]
    split
    · rename_i h
      exact push_shape (S.valid.shape u) (S.shore.readY h)
    exact .inl ⟨rfl,rfl⟩
  | right u =>
    simp only [T,Fin.addCases_right]
    exact S.merged_shape

theorem marked (u j) : RepresentsDir S.board.H ((S.T u).col j) := by
  induction u using Fin.addCases with
  | left u =>
    simp only [T,Fin.addCases_left,tag]
    split
    · rename_i h
      apply S.represent
      rw [col_mul_eq_mulVec_col]
      exact S.shore.repY (S.valid.marked _ _) (congrArg (·.col j)
        (show S.D.Q * S.C.T u = 0 from h))
    exact .inl rfl
  | right u =>
    simp only [T,Fin.addCases_right]
    exact S.merged_marked j

end Stage

end GroupOptimization.GeneralDeltaIP.Astra.Host

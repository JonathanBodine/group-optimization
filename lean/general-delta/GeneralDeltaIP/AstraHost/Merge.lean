import GeneralDeltaIP.AstraHost.Stacked

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The merged private rows and protected stack -/

open findingSeparation_aux_search

namespace Stage

variable (S : Stage)

def keep (u : Fin S.C.t) := S.D.Q * S.C.T u = 0

def survives (j : Fin S.C.e) := S.keep (S.C.owner j)

def moving : Mat ℤ S.C.d S.C.e := fun i j ↦ if S.survives j then 0 else S.C.P i j

abbrev M := grid S.C.M 0 (S.D.Q * S.C.P) (S.D.Q * S.X)
abbrev P := S.D.R * cjoin S.C.P S.X
abbrev channel := cjoin (S.D.proj * S.moving) (S.D.proj * S.X)

theorem discarded {u} (h : ¬ S.keep u) : S.shore.O * S.C.T u = 0 :=
  (one_side (S.valid.shape u) fun j ↦ S.shore.marked_side (S.valid.marked u j)).resolve_left h

theorem move_yes {j} (h : S.survives j) : S.moving.col j = 0 := by
  ext; simp [moving,h]

theorem move_no {j} (h : ¬ S.survives j) : S.moving.col j = S.C.P.col j := by
  ext; simp [moving,h]

theorem keep_zero {j} (h : S.survives j) : (S.D.Q * S.C.P).col j = 0 :=
  (S.valid.col j).zero h

theorem eq_Q : S.D.Q * S.moving = S.D.Q * S.C.P := by
  ext i j
  change (S.D.Q * S.moving).col j i = (S.D.Q * S.C.P).col j i
  by_cases h : S.survives j
  · rw [S.keep_zero h,col_mul_eq_mulVec_col,S.move_yes h,mulVec_zero]
  rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,S.move_no h]

theorem move_zero : S.shore.O * S.moving = 0 := by
  ext i j
  change (S.shore.O * S.moving).col j i = 0
  rw [col_mul_eq_mulVec_col]
  by_cases h : S.survives j
  · rw [S.move_yes h,mulVec_zero]; rfl
  rw [S.move_no h,(S.valid.col j).zero (S.discarded h)]
  rfl

theorem initial_zero : S.moving.submatrix id S.C.I = 0 := by
  ext i j
  have z : S.C.P i (S.C.I j) = 0 := congrFun (congrFun S.valid.clear i) j
  simp [moving,z]

theorem exportMoving {z} (h : Circuits.Circuit (Circuits.null S.C.M) z) :
    RepresentsDir S.shore.xp ((S.shore.readX * S.moving) *ᵥ z) := by
  rw [← mulVec_mulVec]
  apply S.shore.repX
  · by_cases hX : ∃ j, z j ≠ 0 ∧ ¬ S.survives j
    · obtain ⟨j,hj,a⟩ := hX
      have e : S.moving *ᵥ z = S.C.P *ᵥ z := by
        apply sum_equal
        intro l hl
        apply S.move_no
        unfold survives
        rw [← confine (owner := S.C.owner) (row := S.C.owner ∘ S.C.I)
          S.valid.localRows h hj hl]
        exact a
      rw [e]
      rcases S.valid.exports z h j hj with e|⟨i,g⟩
      · exact .inl e
      exact (S.valid.marked _ i).of_dir g
    push Not at hX
    exact .inl (sum_zero fun j hj ↦ S.move_yes (hX j hj))
  rw [mulVec_mulVec,S.move_zero,zero_mulVec]

theorem xp_units : ∃ I : Fin (S.shore.a + S.k) → (Fin S.Yᶜ.card ⊕ Fin (width S.k)),
    S.shore.xp.submatrix id I = 1 := by
  let e : Fin (S.shore.a + S.k) ≃ Fin S.k ⊕ Fin S.shore.a :=
    finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  obtain ⟨f,hf⟩ := S.shore.xunits
  have he : S.shore.xp = S.D.xPlus.submatrix e id := by
    have h : S.shore.readX = S.D.mapX.submatrix e id := by
      rw [Shore.readX,rjoin_eq,Data.mapX]
      ext i j
      change (fromRows S.D.Q S.D.proj) (finSumFinEquiv.symm i) j =
        (fromRows S.D.proj S.D.Q) (finSumFinEquiv.symm i).swap j
      cases finSumFinEquiv.symm i <;> rfl
    unfold Shore.xp
    rw [h]
    rfl
  refine ⟨f ∘ e,?_⟩
  rw [he]
  change (S.D.xPlus.submatrix id f).submatrix e e = 1
  rw [hf,submatrix_one _ e.injective]

theorem protectedStack : (fromBlocks S.M 0 S.channel (tri S.D.t S.k)).IsTotallyUnimodular := by
  have zero : (S.shore.readX * S.moving).submatrix id S.C.I = 0 := by
    rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,S.initial_zero,Matrix.mul_zero]
  have h := stacked S.valid.tu S.valid.units zero S.shore.xp_tu S.xp_units
    (fun _ ↦ S.exportMoving)
  have hp : S.shore.readX * S.moving = rjoin (S.D.Q * S.C.P) (S.D.proj * S.moving) := by
    ext i j
    induction i using Fin.addCases with
    | left i =>
      rw [rjoin_top,← S.eq_Q]
      simp [Shore.readX,Matrix.mul_apply]
    | right i => simp [Shore.readX,Matrix.mul_apply]
  have ht : S.D.Q * S.D.T = 0 := by
    rw [Data.T,← Matrix.mul_assoc,S.shore.common_zero,Matrix.zero_mul]
  have hg : S.D.proj * S.D.T = tri S.D.t S.k := by
    rw [Data.T,← Matrix.mul_assoc,S.shore.common_read',Matrix.one_mul]
  have read {n} (A : Mat ℤ S.C.d n) :
      S.shore.readX * A = rjoin (S.D.Q * A) (S.D.proj * A) := by
    ext i j
    induction i using Fin.addCases <;> simp [Shore.readX,Matrix.mul_apply]
  unfold Shore.xp at h
  rw [hp,mul_fromCols,read,read,ht,hg] at h
  exact split_stack h

theorem mtu : S.M.IsTotallyUnimodular := S.protectedStack.submatrix Sum.inl Sum.inl

end Stage

end GroupOptimization.GeneralDeltaIP.Astra.Host

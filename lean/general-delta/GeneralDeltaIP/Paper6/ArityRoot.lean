import GeneralDeltaChallenges.Paper6Host
import GeneralDeltaIP.Paper6.SignedMinor
import GeneralDeltaIP.Paper6.ArityOrientation
import GeneralDeltaIP.Saturation.Chart

/-! # The nonzero residual columns are oriented links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

theorem star_block (m : ℕ) : (incidence m).submatrix id star = 1 := by
  ext i j
  simp [incidence,star,root,unit,Matrix.one_apply]

theorem Input.Ready.identity (r : B.Ready) : B.board.submatrix id B.base = 1 := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  simp only [Input.board, Input.base, submatrix_apply,id_eq,Function.comp_apply,
    Equiv.symm_apply_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [Matrix.one_apply] using congrFun (congrFun r.normal i) j
    | inr j => simp
  | inr i =>
    cases j with
    | inl j => simpa using congrFun (congrFun r.clear i) j
    | inr j => simpa [Matrix.one_apply] using congrFun (congrFun (star_block m) i) j

open private unit_of_tu from GeneralDeltaIP.PortIntegral.Results

theorem root_unit {D : Matrix (Fin m) (Fin m) ℚ}
    (d : ∀ j, ∃ a b : Site m, D.col j = root a b) (nz : D.det ≠ 0) :
    |D.det| = 1 := by
  choose a b eq using d
  let G : Digraph (m+1) m := ⟨b,a⟩
  let N := G.incidence.submatrix Fin.castSucc id
  have tu := (incidence_tu G).submatrix Fin.castSucc id
  have cast : D = overQ N := by
    ext i j
    change D.col j i = _
    rw [eq]
    simp [root,unit,N,G,Digraph.incidence,overQ,eq_comm]
  rw [cast] at nz ⊢
  have unit := unit_of_tu tu id
  rw [submatrix_id_id] at unit
  exact unit nz

theorem Input.Ready.export_root (r : B.Ready)
    {I : Fin h → Fin n} (hi : basisAt (overQ B.privateRows) I) (j : Fin n) :
    ∃ a b : Site m,
      (residual (overQ B.privateRows) (overQ B.exportRows) I).col j = root a b := by
  obtain ⟨zero,_,emit⟩ := PortMinor.clear _ (overQ B.exportRows) I hi
  by_cases hj : j ∈ Set.range I
  · obtain ⟨i,rfl⟩ := hj
    exact ⟨Fin.last m,Fin.last m,by rw [zero,root,sub_self]⟩
  obtain ⟨x,hx,onb⟩ := fundamental _ I hi _ hj
  rw [emit j x hx.1 onb]
  exact r.coherent x hx ⟨j,onb.1⟩

theorem incidence_overQ (e : Link m) :
    (overQ (incidence m)).col e = root e.val.1 e.val.2 := by
  ext i
  simp [overQ,incidence,unit,root]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

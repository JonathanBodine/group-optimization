import GeneralDeltaIP.Paper6.ArityRoot

/-! # Total unimodularity of the host with all clique columns adjoined -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open private unit_of_tu from GeneralDeltaIP.PortIntegral.Results

theorem Input.Ready.units (r : B.Ready) {d : ℚ} (hd : d ∈ magnitudes (overQ B.board)) :
    d = 1 := by
  let e : (Fin m ⊕ Fin 0) ≃ Fin m := Equiv.sumEmpty _ _
  let f := (Equiv.sumCongr (Equiv.refl (Fin h)) e).trans finSumFinEquiv
  let C := (overQ (incidence m)).submatrix e id
  have left : (overQ B.board).submatrix f (Equiv.refl _) =
      block (overQ B.privateRows) (overQ B.exportRows) C := by
    ext (i|i|i) (j|j) <;>
      simp [f,Input.board,overQ,block,C,e]
    exact Fin.elim0 i
  have tu : unitFull (overQ B.privateRows) := unit_of_tu r.tu
  rw [← permute _ f (Equiv.refl _),left,mem_magnitudes_iff tu] at hd
  obtain ⟨I,hi,hd⟩ := hd
  let M := (residual (overQ B.privateRows) (overQ B.exportRows) I).fromCols
    (overQ (incidence m))
  have right : M.submatrix e (Equiv.refl _) =
      remaining (overQ B.privateRows) (overQ B.exportRows) C I := by
    ext (i|i) (j|j) <;> first | rfl | exact Fin.elim0 i
  rw [← right,permute] at hd
  obtain ⟨nz,J,eq⟩ := hd
  rw [← eq]
  apply root_unit _ (abs_ne_zero.mp (eq.trans_ne nz))
  intro j
  change ∃ a b, M.col (J j) = root a b
  cases J j with
  | inl i => exact r.export_root hi i
  | inr i => exact ⟨_,_,incidence_overQ i⟩

theorem Input.Ready.host_tu (r : B.Ready) : B.board.IsTotallyUnimodular := by
  apply Saturation.isTotallyUnimodular_of_identity r.identity
  intro J
  let z := (B.board.submatrix id J).det
  by_cases zero : z = 0
  · exact ⟨0,zero.symm⟩
  have eq : ((overQ B.board).submatrix id J).det = (z : ℚ) :=
    (Int.cast_det (B.board.submatrix id J)).symm
  have one := r.units (show |(z : ℚ)| ∈ magnitudes (overQ B.board) from
    ⟨abs_ne_zero.mpr (by exact_mod_cast zero),J,congrArg abs eq⟩)
  have absOne : |z| = 1 := by exact_mod_cast one
  rcases eq_or_eq_neg_of_abs_eq absOne with pos|neg
  · exact ⟨1,pos.symm⟩
  exact ⟨-1,by simpa [z] using neg.symm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

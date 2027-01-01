import GeneralDeltaIP.Paper6.ArityNumber

/-! # Every selected cell has a regular triangular completion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open DisplayTree Replication Saturation
namespace Input
variable {N : ℕ} {e : Labels m n ≃ Fin N} {u : Labels m n → Labels m n}

theorem Ready.tags (r : B.Ready) (ok : B.Controlled u) (large : 3 ≤ m) {D : Set (Labels m n)}
    (cell : B.Cell u D) :
    PortChart.tagged (sectionSpace (rowSpace B.board) D) (project (rowSpace B.board) D) := by
  have reg : Regular (rowSpace B.board) := ⟨_,_,r.host_tu,rfl⟩
  rcases cell with rfl|⟨j,rfl⟩|⟨k,rfl⟩
  · exact tagged_small reg (by simp)
  · exact ((r.reduce u ok large).1 j).2
  exact tagged_small reg ((cutOrder_le_card _ _).trans (by simp))

theorem Ready.one (r : B.Ready) (e : Labels m n ≃ Fin N) :
    Cap.AtMost (Cap.rowSpace (B.matrix e)) 1 ∧
      modTwo (Cap.rowSpace (B.matrix e)) = rowSpace (B.matrix e) :=
  tu_lift (r.host_tu.submatrix id e.symm)

theorem Ready.bits (r : B.Ready) (e : Labels m n ≃ Fin N) (X : Finset (Fin N))
    (p : Bool) : modTwo (segment (Cap.rowSpace (B.matrix e)) X p) =
      copies (slice (rowSpace B.board) (back e X) p) (position e X) := by
  obtain ⟨hc,eq⟩ := tu_lift r.host_tu
  rw [matrix_rational,ordered,modTwo_copies (position_onto e X)]
  cases p
  · exact congrArg (fun W ↦ copies W (position e X))
      ((project_modTwo_of_atMost_one hc _).symm.trans
        (congrArg (fun U ↦ project U (back e X)) eq))
  exact congrArg (fun W ↦ copies W (position e X))
    ((modTwo_sectionSpace_of_atMost_one hc _).trans
      (congrArg (fun U ↦ sectionSpace U (back e X)) eq))

theorem Ready.promise (r : B.Ready) (ok : B.Controlled u) (large : 3 ≤ m) {X : Finset (Fin N)}
    (cell : B.Cell u (back e X)) :
    Shore.block (segment (Cap.rowSpace (B.matrix e)) X true)
      (segment (Cap.rowSpace (B.matrix e)) X false) := by
  have cap (p) : Cap.rho (segment (Cap.rowSpace (B.matrix e)) X p) = 1 := le_antisymm
    ((segmentCap _ _ _).trans (Cap.rho_le_iff.mpr (r.one e).1)) (Cap.rho_pos _)
  refine ⟨Submodule.map_mono (sectionSpace_le_project _ _),cap _,cap _,?_⟩
  rw [r.bits,r.bits]
  exact PortChart.taggedCopies _ _ _ (r.tags ok large cell)

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

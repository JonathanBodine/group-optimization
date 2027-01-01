import GeneralDeltaIP.Paper6.ArityNetwork

/-! # Adjoining an unused terminal does not alter the prescribed row space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Input

def pad (B : Input h m n) : Input h (m+1) n :=
  ⟨B.privateRows,Matrix.of (fun i j ↦ Fin.cons (α := fun _ : Fin (m+1) ↦ ℤ) 0 (fun a ↦ B.exportRows a j) i),B.pivot⟩

theorem Ready.pad (r : B.Ready) : B.pad.Ready := by
  refine ⟨r.tu,r.normal,?_,?_⟩
  · ext i j
    cases i using Fin.cases with
    | zero => simp [Input.pad]
    | succ i => simpa [Input.pad] using congrFun (congrFun r.clear i) j
  intro x hx unit
  obtain ⟨a,b,eq⟩ := r.coherent x hx unit
  refine ⟨a.succ,b.succ,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => simp [Input.pad,overQ,root,Local.unit,Ne.symm (Fin.succ_ne_zero a),Ne.symm (Fin.succ_ne_zero b),mulVec,dotProduct]
  | succ i =>
    simpa [Input.pad,overQ,root,Local.unit,mulVec] using congrFun eq i

theorem pad_export (B : Input h m n) (q : Site (m+1) → ℚ) :
    pin q ᵥ* rat B.pad.exportRows = pin (q ∘ Fin.succ) ᵥ* rat B.exportRows := by
  ext i
  simp [pin,vecMul,dotProduct,pad,rat,Fin.sum_univ_succ]

theorem pad_permits (B : Input h m n) (q : Site (m+1) → ℚ) (w : Fin n → ℚ) :
    B.pad.permits q w ↔ B.permits (q ∘ Fin.succ) w := by
  rw [permits,pad_export]
  rfl

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

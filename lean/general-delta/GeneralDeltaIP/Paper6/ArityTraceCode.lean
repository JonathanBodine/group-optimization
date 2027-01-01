import GeneralDeltaIP.Paper6.ArityPivotCode

/-! # Writing the increments of the kernel trace -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

open Finset Matrix Function Polyhedra Binary PortMinor Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {p k n d v : Ω → ℕ}
  {T : ∀ i, Mat ℤ (p i) (n i)} {A : ∀ i, Mat ℤ (d i) (n i)}
  {U : ∀ i, Wing (v i) (n i)}

section
variable {d n : ℕ} (A : Mat ℤ d n) (a : Fin (d+1)) (j : Fin n)

def next : ℤ := if h : a.val < d then A ⟨a.val,h⟩ j else 0

def prev : ℤ := if h : a.val = 0 then 0 else A ⟨a.val-1,by omega⟩ j

end

variable {a : ∀ i, Fin (d i+1)} {j : ∀ i, Fin (n i)}

theorem nextCode (active : SP E (fun i ↦ .integerMatrix (A i)))
    (row : SP E (fun i ↦ .idx (a i).val)) (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (next (A i) (a i) (j i))) := by
  refine (row.lt active.len).branchOn ?_ ?_
  · intro F l
    have y := (active.pull l).get (i := fun i ↦ ⟨(a i.val).val,i.property⟩) (row.pull l)
    exact (y.entry (col.pull l)).congr fun i ↦ by rw [next,dite_eq_left i.property]
  intro F l
  exact (Run.zeroQ F).congr fun i ↦ by simp [next,i.property]

theorem prevCode (active : SP E (fun i ↦ .integerMatrix (A i)))
    (row : SP E (fun i ↦ .idx (a i).val)) (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (prev (A i) (a i) (j i))) := by
  refine (row.eq (Run.zero E)).branchOn ?_ ?_
  · intro F l
    exact (Run.zeroQ F).congr fun i ↦ by simp [prev,i.property]
  intro F l
  have y := (active.pull l).get
    (i := fun i ↦ ⟨(a i.val).val-1,by have h := i.property; omega⟩)
    ((row.pull l).sub (Run.one F))
  exact (y.entry (col.pull l)).congr fun i ↦ by rw [prev,dite_eq_right i.property]

theorem traceCode (active : SP E (fun i ↦ .integerMatrix (A i)))
    (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector (fun a ↦ increments (A i) a (j i))) := by
  refine (active.len.add (Run.one E)).vec fun F l a ↦ ?_
  have x := nextCode (E := F) (a := fun i ↦ i.2) (active.pull l) a (col.pull l)
  have y := prevCode (E := F) (a := fun i ↦ i.2) (active.pull l) a (col.pull l)
  exact (x.subQ y).congr fun i ↦ by simp [increments,next,prev]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

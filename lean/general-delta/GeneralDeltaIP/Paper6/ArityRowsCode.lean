import GeneralDeltaIP.Paper6.ArityPivotCode

/-! # Explicit output of the row-oriented chart -/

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

def rowPart {p d n : ℕ} (T : Mat ℤ p n) (A : Mat ℤ d n) : Value :=
  let row := fun i ↦ Value.pair (.integerVector (rows T A i ∘ Sum.inl))
    (.integerVector (rows T A i ∘ Sum.inr))
  .pair (.vec p (row ∘ Sum.inl)) (.vec d (row ∘ Sum.inr))

theorem marksCode {a : ∀ i, Fin (d i)}
    (size : SP E (fun i ↦ .idx (d i))) (row : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .integerVector (marks (d i) (a i))) := by
  have head : SP E (fun i ↦ .idx (a i).castSucc.val) := row
  have last : SP E (fun i ↦ .idx (Fin.last (d i)).val) := size
  refine (size.add (Run.one E)).vec fun F l j ↦ ?_
  have y := (j.eqFin (last.pull l)).ite (Run.oneQ F).negQ (Run.zeroQ F)
  refine ((j.eqFin (head.pull l)).ite (Run.oneQ F) y).congr fun i ↦ ?_
  by_cases h : i.2 = (a i.1).castSucc
  · simp [h,marks]
  by_cases k : i.2 = Fin.last (d i.1)
  · simp [k,marks,← apply_ite Value.rat]
  simp [h,k,marks]

theorem rowsCode (base : SP E (fun i ↦ .integerMatrix (T i)))
    (active : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ rowPart (T i) (A i)) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine base.len.vec fun F l a ↦ ?_
    refine ((base.pull l).get (i := fun i ↦ i.2) a).both (Q := fun _ _ ↦ True) ?_
    refine ((active.len.pull l).add (Run.one F)).vec fun D _ _ ↦ ?_
    exact (Run.zeroQ D).congr fun _ ↦ by simp [rows]
  refine active.len.vec fun F l a ↦ ?_
  have code := marksCode (E := F) (a := fun i ↦ i.2) (active.len.pull l) a
  exact ((active.pull l).get (i := fun i ↦ i.2) a).both code

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

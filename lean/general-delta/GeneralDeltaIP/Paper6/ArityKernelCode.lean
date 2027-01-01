import GeneralDeltaIP.Paper6.ArityRowsCode
import GeneralDeltaIP.Paper6.ArityTraceCode

/-! # Explicit output of the kernel-oriented chart -/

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

def kernelPart {p d n k : ℕ} (T : Mat ℤ p n) (A : Mat ℤ d n) (e : Fin p ⊕ Fin k ≃ Fin n) : Value :=
  let K := Charts.kernel T A e
  let col := fun i ↦ Value.pair (.integerVector (fun a ↦ K i (.inl (.inl a))))
    (.pair (.integerVector (fun b ↦ K i (.inl (.inr b)))) (.integerVector (K i ∘ Sum.inr)))
  .vec k col

theorem negColCode {j : ∀ i, Fin (n i)}
    (matrix : SP E (fun i ↦ .integerMatrix (T i)))
    (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector (fun a ↦ - T i a (j i))) := by
  refine matrix.len.vec fun _ l a ↦ ?_
  have row := (matrix.pull l).get (i := fun i ↦ i.2) a
  exact (row.entry (col.pull l)).negQ.congr fun _ ↦ by simp

theorem idRowCode {a : ∀ i, Fin (k i)}
    (size : SP E (fun i ↦ .idx (k i))) (index : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .integerVector ((1 : Mat ℤ (k i) (k i)) (a i))) := by
  refine size.vec fun _ l b ↦ ?_
  exact (identityCode (index.pull l) b).congr fun _ ↦ by simp [Matrix.one_apply]

theorem kernelCode {e : ∀ i, Fin (p i) ⊕ Fin (k i) ≃ Fin (n i)}
    (base : SP E (fun i ↦ .integerMatrix (T i)))
    (active : SP E (fun i ↦ .integerMatrix (A i)))
    (right : SP E (fun i ↦ points (e i ∘ Sum.inr))) :
    SP E (fun i ↦ kernelPart (T i) (A i) (e i)) := by
  refine right.len.vec fun F l j ↦ ?_
  have col := (right.pull l).get (i := fun i ↦ i.2) j
  have x := negColCode (E := F) (j := fun i ↦ e i.1 (.inr i.2)) (base.pull l) col
  have y := idRowCode (E := F) (a := fun i ↦ i.2) (right.len.pull l) j
  have z := traceCode (E := F) (j := fun i ↦ e i.1 (.inr i.2)) (active.pull l) col
  exact x.both (y.both z)

theorem chartCode : ChartCode := by
  intro Ω src v n U data valid
  have arg := bitData_iff.mp data
  refine ⟨fun i ↦ (rest (valid i)).card,fun i ↦ order (valid i),?_,fun i ↦ prepared (valid i)⟩
  refine bitData_iff.mpr (Binary.map arg.fst arg.snd fun E h ↦ ?_)
  have p := leftCode valid h.snd h.fst
  have mask := remaining valid p h.fst
  have r := mask.orderedIndices (r := fun i ↦ (rest (valid i)).card) fun _ ↦ rfl
  have k := kernelCode (e := fun i ↦ order (valid i)) h.snd.fst h.snd.snd.fst r
  have l := rowsCode h.snd.fst h.snd.snd.fst
  exact (p.both r).both (k.both l)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

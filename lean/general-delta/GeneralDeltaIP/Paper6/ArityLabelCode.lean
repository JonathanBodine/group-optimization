import GeneralDeltaIP.Paper6.AritySiteCode
import GeneralDeltaIP.Paper6.WingResults

/-! # Preparing the local matrices, ordered physical labels and ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

variable {R : ∀ i, Profile (B i) (v i)}

theorem physicalPos {j : ∀ i, Fin (n i)} (index : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (names (m i) (n i) (Input.physical (m i) (j i))).val) := by
  exact index.congr fun i ↦ by rw [Number.physical]; rfl

theorem labelCode {j : ∀ i, Fin (n i)} (arg : SP E (fun i ↦ profile (R i)))
    (index : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ points ((R i).label (j i))) := by
  let f := fun i ↦ names (m i) (n i) (Input.physical (m i) (j i))
  have mask := arg.fst.get (i := f) (physicalPos (m := m) index)
  have ids := mask.orderedIndices (r := fun i ↦ (R i).width (j i)) fun _ ↦ rfl
  refine ids.congr fun i ↦ congrArg (Value.vec _) ?_
  funext l
  change Value.idx (Shore.label (R i).S (f i) l).val = _
  have loc := (R i).location (j i) l
  rw [Number.physical (i := (R i).label (j i) l)] at loc
  exact congrArg (fun u ↦ Value.idx (u : Fin (Number.count (m i) (n i))).val) loc

open Draw

def incoming {h m n v : ℕ} {B : Input h m n} (R : Profile B v) (j : Fin n) : Value :=
  let i := names m n (Input.physical m j)
  .pair (points (R.label j)) (.pair (PortChart.boardData (R.D i))
    (.pair (points (port R.z i)) (points (port R.a i))))

theorem incomingCode {j : ∀ i, Fin (n i)} (arg : SP E (fun i ↦ profile (R i)))
    (index : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ incoming (R i) (j i)) := by
  let f := fun i ↦ names (m i) (n i) (Input.physical (m i) (j i))
  have pos := physicalPos (m := m) index
  have ids := labelCode (R := R) (j := j) arg index
  have board := arg.snd.fst.get (i := f) pos
  have z := portCode (a := fun i ↦ (R i).z) (j := f) arg.snd.snd.snd.snd pos
  have a := portCode (a := fun i ↦ (R i).a) (j := f) arg.snd.snd.snd.fst pos
  exact ids.both (board.both (z.both a))

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

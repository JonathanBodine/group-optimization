import GeneralDeltaIP.AstraThree.Prior

/-! # Theorem 11.3. Read the selected signed vertex rows and each private block. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

open GroupConstrainedIP.Certificates TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {F : ∀ i, Frame (n i)} {b : ∀ i, Fin (n i)}

theorem signCode (a : SP E (fun i ↦ source (F i))) (u : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .vec (verts (F i)).card fun j ↦ .bit ((block (F i) (b i)).positive j)) := by
  have bits := (a.snd.snd.snd.fst.get u).snd
  have v := vertsCode a
  have ids := v.orderedIndices (r := fun i ↦ (verts (F i)).card) fun _ ↦ rfl
  refine ids.len.vec fun _ t j ↦ ?_
  exact ((bits.pull t).mem (i := fun i ↦ vr (F i.1) i.2)
    ((ids.pull t).get (i := fun i ↦ i.2) j)).neg.congr fun _ ↦ rfl

theorem tagCode (a : SP E (fun i ↦ source (F i))) :
    SP E (fun i ↦ tags (F i)) := by
  refine (vertsCode a).both (a.snd.snd.fst.len.vec fun _ l j ↦ ?_)
  exact ((a.snd.snd.fst.pull l).get (i := fun i ↦ i.2) j).both
    (signCode (Ω := Steps n) (F := fun i ↦ F i.1) (b := fun i ↦ i.2) (a.pull l) j)

theorem squareCode {p : Ω → ℕ} {M : ∀ i, Mat ℤ (p i) (n i)}
    {X : ∀ i, Finset (Fin (p i))} {Y : ∀ i, Finset (Fin (n i))}
    (a : SP E (fun i ↦ .integerMatrix (M i)))
    (x : SP E (fun i ↦ .mask (X i))) (y : SP E (fun i ↦ .mask (Y i))) :
    SP E (fun i ↦ .integerMatrix
      ((M i).submatrix ((X i).orderEmbOfFin rfl) ((Y i).orderEmbOfFin rfl))) := by
  have h : SP E (fun i ↦ .mat (overQ (M i))) := a
  have hx := x.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  have hy := y.orderedIndices (r := fun i ↦ (Y i).card) fun _ ↦ rfl
  exact (h.pickRows hx).pickColumns hy

theorem codeBlock (a : SP E (fun i ↦ source (F i))) (u : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ (block (F i) (b i)).data) := by
  have v := a.snd.snd.snd.snd
  have c := a.snd.snd.fst.get u
  have M := squareCode v.fst (rowsCode a u) c
  have P := squareCode v.snd (vertsCode a) c
  exact (a.fst.both (c.card.both M)).both ((signCode a u).both P)

theorem denseCode (a : SP E (fun i ↦ source (F i))) :
    SP E (fun i ↦ dense (F i)) := by
  refine a.fst.both (a.snd.snd.fst.len.vec fun _ l j ↦ ?_)
  exact codeBlock (Ω := Steps n) (F := fun i ↦ F i.1) (b := fun i ↦ i.2) (a.pull l) j

end GroupOptimization.GeneralDeltaIP.Astra.Three

import GeneralDeltaIP.AstraThree.BlockCode
import GeneralDeltaIP.Paper6.ArityTheorem

/-! # Theorem 11.3. One binary program for all replacement networks and trace bases. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

open GroupConstrainedIP.Certificates TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {F : ∀ i, Frame (n i)} {b : ∀ i, Fin (n i)}

theorem algorithm (h : ∀ i, Coupled (F i)) :
    ∃ R : ∀ i, Result (F i), BitData (fun i ↦ source (F i)) (fun i ↦ (R i).data (F i)) ∧
      ∀ i, LocalData (F i) (R i) := by
  let src := fun i ↦ source (F i)
  have arg : TrimodularIP.Margin.Binary src src := TrimodularIP.Margin.Binary.arg _ _
  have d : BitData src (fun i ↦ dense (F i)) :=
    bitData_iff.mpr (TrimodularIP.Margin.Binary.map arg.fst arg (fun _ a ↦ denseCode (F := F) a))
  have top := TrimodularIP.Margin.Binary.map (z := fun i ↦ tags (F i)) arg.fst arg
    (fun _ a ↦ tagCode (F := F) a)
  obtain ⟨v,R,D,ok,good⟩ := Explicit.completeCode (B := fun i j ↦ (block (F i) j).raw)
    (Splice.denseCode (B := fun i j ↦ block (F i) j) d)
    (fun i j ↦ (ready (F i) (h i)).coherent j)
  exact ⟨fun i ↦ ⟨v i,R i,D i⟩,bitData_iff.mpr (top.pair (bitData_iff.mp ok)),fun i ↦
    ⟨fun j ↦ (good i j).1,fun j ↦ (good i j).2⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Three

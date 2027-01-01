import GeneralDeltaIP.Paper6.PartitionCode

/-! # Two rounds of deterministic binary partition refinement -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Partitions GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode RecoverRegular
open TrimodularIP.Margin

theorem partitionCode : PartitionCode := by
  intro Ω src r n A K data anchors
  obtain ⟨L,ls⟩ := enumeration (limit false)
  obtain ⟨H,hs⟩ := enumeration (limit true)
  let B := fun i ↦ boundary (A i)
  let q := fun i ↦ loop L (B i) (K i) id id (n i)
  let p := fun i ↦ loop H (B i) (K i) (q i) (q i) (n i)
  have arg := bitData_iff.mp data
  refine ⟨q,p,bitData_iff.mpr ?_,fun i ↦ ?_⟩
  · refine Binary.map arg.fst (arg.pair (bitData_iff.mp anchors)) fun E inputs ↦ ?_
    have table := boundaryCode (A := A) inputs.fst
    have initial : SP E (fun i ↦ classes (id : Fin (n i) → Fin (n i))) :=
      table.len.vec fun _ _ j ↦ j
    have first := loopCode ls table inputs.snd initial
    exact first.both (loopCode hs table inputs.snd first)
  have shown := (display (A i)).1
  exact upperRound hs shown (lowerRound ls shown (K i))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

import OAI.Optimization.LinearProgramming.Compression.InnerPhases
import OAI.Optimization.LinearProgramming.Lattice.BitRoundSession
import OAI.Optimization.LinearProgramming.OracleSpec.WordDialogueDeployment

/-!
# Reusing the sign-rounding driver of the LP library
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec Lattice Lattice.Bit
open scoped Classical



open OAI ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming.Compression.Inner

def serialize : Procedure Round.actionCode (WordDialogue.actionCode Driver.carryCode)
    Round.wire := by
  let yes := Driver.Probe.leftP (prodCode (id : Word → Word) Driver.carryCode) Driver.signPacketP
  let row := first intRowCode Driver.carryCode
  let carry := second intRowCode Driver.carryCode
  let query := Driver.Probe.rightP (id : Word → Word) ((Driver.signPacketP.comp row).pair carry)
  refine (casesSum yes query).result ?_
  rintro (x|⟨a,c⟩)
  · rfl
  · simp [Round.wire,WordDialogue.actionCode,sumCode,prodCode,pairBits,quoteBits_eq_frame]

theorem input_encoding :
    Driver.rawDispatchCode = WordDialogue.stateCode Driver.inputCode Driver.carryCode := by
  funext x
  rcases x with x|⟨a,c⟩
  · rfl
  simp [Driver.rawDispatchCode,WordDialogue.stateCode,sumCode,prodCode,pairBits,
    quoteBits_eq_frame]

/-- The LP library's fixed sign-rounding computation with serialized rows
both for its queries and for the final answer. -/
def procedure : WordDialogue.ProcedureOf Driver.inputCode Driver.carryCode
    (Driver.dispatch Driver.actualKernels) := by
  unfold WordDialogue.ProcedureOf
  rw [← input_encoding]
  exact (serialize.comp (Round.dispatchP Driver.actualKernelCode)).congrFun
    (Round.wire_dispatch _)

def machine := WordDialogue.machine procedure

def input (p M : ℕ) := Driver.inputCode (p,M)

end GroupOptimization.TrimodularIP.PriceReduction

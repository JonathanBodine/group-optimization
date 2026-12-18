import OAI.Optimization.LinearProgramming.Lattice.BitProbeRatios
import OAI.Optimization.LinearProgramming.Lattice.BitRoundCodes
import OAI.Optimization.LinearProgramming.OracleSpec.WordDialogueDeployment

/-! One adaptive transition table for every ambient dimension and every binary radius.
Each outgoing request carries the exact signed row, and the persistent continuation
contains only its row history and the state of one current residual probe. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
namespace Driver

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure
open OracleSpec

structure KernelCode (f : Kernels) where
  projection : Procedure (prodCode unaryCode intMatrixCode) intMatrixCode f.projection
  selector : Procedure (prodCode Nat.bits Probe.ratListCode) (prodCode Nat.bits intRowCode) f.selector
  assemble : Procedure (prodCode (prodCode unaryCode unaryCode) intMatrixCode) intRowCode f.assemble

variable {A B C D : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word} {ed : D → Word}

/-- Case analysis with ordinary local context retained on both branches. -/
noncomputable def casesWithP (b₀ : B) (c₀ : C) {f : A × B → D} {g : A × C → D}
    (p : Procedure (prodCode ea eb) ed f) (q : Procedure (prodCode ea ec) ed g) :
    Procedure (prodCode ea (sumCode eb ec)) ed (fun x : A × (B ⊕ C) =>
      (x.2.elim (fun b => f (x.1,b)) (fun c => g (x.1,c)))) := by
  let a := first ea (sumCode eb ec)
  let choice := second ea (sumCode eb ec)
  let b := (casesSum (identity eb) (constant ec eb b₀)).comp choice
  let c := (casesSum (constant eb ec c₀) (identity ec)).comp choice
  let tag := (head.precompose (sumCode eb ec)).comp choice
  refine (conditional tag (q.comp (a.pair c)) (p.comp (a.pair b))).congrFun ?_
  rintro ⟨x,y⟩
  cases y <;> rfl

noncomputable def probeParamsP {f : Kernels} (p : KernelCode f) :
    Procedure envCode Probe.paramsCode (probeParams f) := by
  let base := first (prodCode inputCode unaryCode) intMatrixCode
  let input := (first inputCode unaryCode).comp base
  let dim := (first unaryCode Nat.bits).comp input
  let old := second (prodCode inputCode unaryCode) intMatrixCode
  exact (dim.pair (searchPrecisionP.comp input)).pair (p.projection.comp (dim.pair old))

noncomputable def requestOfP : Procedure Probe.actionCode (prodCode intRowCode Probe.carryCode) requestOf :=
  (casesSum (constant Probe.resultCode (prodCode intRowCode Probe.carryCode) ([],default))
    (identity (prodCode intRowCode Probe.carryCode))).congrFun (by rintro (x|y) <;> rfl)

def rawDispatchCode := sumCode inputCode (prodCode (id : Word → Word) carryCode)

end Driver
end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI

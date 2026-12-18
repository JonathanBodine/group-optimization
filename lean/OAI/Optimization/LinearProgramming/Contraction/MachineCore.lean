import OAI.Optimization.LinearProgramming.RAM.Code
import OAI.Optimization.LinearProgramming.Contract.AppOracleMachine

/-! ## Running certified scalar RAM blocks inside the arithmetic-oracle machine

The ordinary block executes every original instruction, with the oracle transcript untouched.
Only calls to the genuine `query` instruction may add records. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Contraction
namespace Machine

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.Contract

/-- Erase the oracle instruction into a halt. Every run that ends live therefore stayed
entirely inside ordinary scalar instructions. This view is used only in the simulation proof. -/
def coreView (p : OracleProgram) : Program := p.map fun
  | .core i => i
  | .query .. => .halt 0

/-- The structured RAM block occupies its actual slice inside the larger oracle program. -/
def CoreAt (p : OracleProgram) (pc : ℕ) (body : List Instr) : Prop :=
  ∃ before after, before.length = pc ∧ p = before ++ body.map OracleInstr.core ++ after

theorem CoreAt.view {p : OracleProgram} {pc : ℕ} {body : List Instr} (h : CoreAt p pc body) :
    CodeAt (coreView p) pc body := by
  obtain ⟨pre,post,hlen,rfl⟩ := h
  exact ⟨coreView pre, coreView post, by simpa [coreView] using hlen, by simp [coreView, List.map_map, Function.comp_def]⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

end Machine
end Contraction
end LinearProgramming
end Optimization
end OAI

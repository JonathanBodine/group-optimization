import OAI.Optimization.LinearProgramming.OracleSpec.CompilerProof
import Lean.Elab.Tactic.Omega

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace OracleSpec
namespace BitProgram

open BitCode

variable {p : BitProgram}

def Config.memory (c : p.Config) : Memory p.stackCount := ⟨c.store,c.bufferRev,c.transcript⟩

theorem tick_active (o : WordOracle) (c : p.Config) (i : Fin p.states) (h : c.pc = some i) :
    p.tick o c = some (perform p o c.memory (p.instruction i (c.store (p.scan i)).head?)) := by
  rcases c with ⟨pc,s,b,h₀⟩
  change pc = some i at h; subst pc
  unfold tick
  simp only [Option.bind_eq_bind,Option.bind_some]
  cases p.instruction i (s (p.scan i)).head? <;> rfl

theorem tick_decompose {o : WordOracle} {c d : p.Config} {k : ℕ}
    (h : p.tick o c = some (k,d)) :
    ∃ i, c.pc = some i ∧ perform p o c.memory (p.instruction i (c.store (p.scan i)).head?) = (k,d) := by
  cases hi : c.pc with
  | none => simp [tick,hi] at h
  | some i => exact ⟨i,rfl,Option.some.inj ((tick_active o c i hi).symm.trans h)⟩

end BitProgram
end OracleSpec
end LinearProgramming
end Optimization
end OAI

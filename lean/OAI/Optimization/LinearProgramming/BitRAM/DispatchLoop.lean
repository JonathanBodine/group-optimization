import OAI.Optimization.LinearProgramming.BitRAM.Dispatch

/-! Iterating a real encoded transition, including the RAM loop tests and access to the
fixed halt sentinel, simulates a complete bit-program run with a uniform step bound. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace BitRAM
namespace Dispatch
open RAM OracleSpec

def limitReg := 26

theorem tick_positive {p : BitProgram} {o : WordOracle} {c d : p.Config} {k : ℕ}
    (hr : p.tick o c = some (k,d)) : 0 < k := by
  cases h : c.pc with
  | none => simp [BitProgram.tick,h] at hr
  | some q =>
    cases hi : p.instruction q (c.store (p.scan q)).head? <;>
      simp [BitProgram.tick,h,hi] at hr <;> omega

theorem tick_running {p : BitProgram} {o : WordOracle} {c d : p.Config} {k : ℕ}
    (hr : p.tick o c = some (k,d)) : ∃ q, c.pc = some q := by
  cases h : c.pc with
  | none => simp [BitProgram.tick,h] at hr
  | some q => exact ⟨q,rfl⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem reset_limit {safe : RAM.Memory K → Prop} {p : BitProgram} {m : RAM.Memory K}
    (h : safe m) (h' : safe (m.putIndex limitReg p.states)) :
    Block.Eval safe (.op (.addrConst limitReg p.states)) m 1 (m.putIndex limitReg p.states) :=
  .op h h' (fun _ => rfl)

end Dispatch
end BitRAM
end LinearProgramming
end Optimization
end OAI

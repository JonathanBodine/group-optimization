import OAI.Optimization.LinearProgramming.Compression.SignWireResidentData
import OAI.Optimization.LinearProgramming.Compression.SignWireHighShell

/-! The persistent outer numeric state, independent of the code serving a row. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace SignWire
open RAM MinorProxyCache

def ResidentHigh {n : ℕ} (mag : ℕ → ℚ) (L : Buffers) (fuel prec C R cap base : ℕ)
    (P : ℚ → Prop) (raw : Memory ℚ) : Prop :=
  ∃ old caller, ResidentNumeric (n:=n) mag L fuel prec C R base P old caller ∧
    HighShell raw old caller cap base (n+1)

theorem ResidentHigh.ofFrame {n fuel prec C R cap base : ℕ} {mag : ℕ → ℚ} {L : Buffers}
    {P : ℚ → Prop} {raw t : Memory ℚ} (h : ResidentHigh (n:=n) mag L fuel prec C R cap base P raw)
    (data : t.data=raw.data) (even : BitRAM.StableEven raw t) :
    ResidentHigh (n:=n) mag L fuel prec C R cap base P t := by
  obtain ⟨old,caller,seed,shell⟩ := h
  exact ⟨old,caller,seed,shell.ofFrame data even⟩

end SignWire
end Compression
end LinearProgramming
end Optimization
end OAI

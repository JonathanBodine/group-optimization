import OAI.Optimization.LinearProgramming.Compression.PowerPairPackingRun
import OAI.Optimization.LinearProgramming.Compression.ScalarPowerToken
import OAI.Optimization.LinearProgramming.Compression.ProxyRegisterBits

/-! Instantiation of the total pair preparation algorithm with the native
rational-scalar-to-binary compiler and an explicit register bit bound. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open OAI.Optimization.LinearProgramming.RAM

theorem rationalPowerTokenEmitter {w : ℕ} {P : ℚ → Prop}
    (closed : ∀ v : ℕ, v ≤ 2^(2*w+2) → P (v : ℚ)) :
    PowerTokenEmitterSpec scalarExponentTokenBlock w P := by
  intro m x base out hm hx hb ho hbase hout hw
  exact scalarExponentTokenBlock_spec m x w base out hm hx hb ho hbase hout hw closed

end Compression
end LinearProgramming
end Optimization
end OAI

import OAI.Optimization.LinearProgramming.Lattice.Bisection
import OAI.Optimization.LinearProgramming.RAM.CallableControl
import OAI.Optimization.LinearProgramming.RAM.CallableOddBlock

/-! Native reentrant bisection. All persistent caller registers, including
indirect array pointers, occupy the odd bank. The even bank can be repopulated
for every native sign call. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace DyadicRAM
open RAM RAM.Callable OAI.Optimization.LinearProgramming.Lattice

theorem callee_safe {P : ℚ → Prop} {c m : Memory ℚ} (h : (Odd.memory c m).AllData P) :
    c.AllData P := fun i => by simpa only [Odd.data_even] using h (2*i)

theorem caller_safe {P : ℚ → Prop} {c m : Memory ℚ} (h : (Odd.memory c m).AllData P) :
    m.AllData P := fun i => by simpa only [Odd.data_slot] using h (Odd.slot i)

end DyadicRAM
end Compression
end LinearProgramming
end Optimization
end OAI

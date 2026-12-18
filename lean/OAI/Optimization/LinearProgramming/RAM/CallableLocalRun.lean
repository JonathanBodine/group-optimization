import OAI.Optimization.LinearProgramming.RAM.CallableBase
import OAI.Optimization.LinearProgramming.RAM.CallableLocal

/-! Compose a verified finite address-tape initializer with a relocatable program. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM
namespace Callable

variable {K : Type*}

def trimMemory (cap : ℕ) (m : Memory K) : Memory K := ⟨m.data,fun j => if j≤cap then m.index j else 0⟩

end Callable
end RAM
end LinearProgramming
end Optimization
end OAI

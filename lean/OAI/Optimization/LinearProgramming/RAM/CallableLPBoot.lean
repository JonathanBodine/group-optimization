import OAI.Optimization.LinearProgramming.RAM.CallableTwoBoot
import OAI.Optimization.LinearProgramming.RAM.FrameFirstHeader

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM
namespace Callable
namespace Boot

open Call Tape

/-- The compiler evaluates the register-address and time envelope as ordinary natural
address arithmetic. It reads the two input dimensions and uses no input scalar value. -/
def lpTimeFloor (registerBound C E : ℕ) : AddressTerm 2 :=
  let n : AddressTerm 2 := .reg 0+.reg 1
  .val registerBound+2*n+3+.val C * addressPower (n+1) E

@[simp] theorem lpTimeFloor_value (registerBound C E m d : ℕ) :
    (lpTimeFloor registerBound C E).value (dimensions m d) =
      registerBound+2*(m+d)+3+polyBound C E (m+d) := by
  simp [lpTimeFloor,AddressTerm.value,AddressOp.value,dimensions,polyBound]

end Boot
end Callable
end RAM
end LinearProgramming
end Optimization
end OAI

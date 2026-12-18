import OAI.Optimization.LinearProgramming.Compression.CallableQueryBound
import OAI.Optimization.LinearProgramming.PrimalDual.RAMBudget

/-! The uniform reentrant reset capacity is computed by actual address arithmetic.
No dimensions, precision-dependent capacities or return addresses are runtime code literals. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open OAI.Optimization.LinearProgramming.RAM RAM.Tape
open scoped BigOperators

/-- Saturating subtraction implements a maximum without a new RAM operation. -/
def maxAddressTerm {r : ℕ} (a b : AddressTerm r) : AddressTerm r := a+(b-a)

@[simp] theorem maxAddressTerm_value {r : ℕ} (a b : AddressTerm r) (env : Fin r → ℕ) :
    (maxAddressTerm a b).value env=max (a.value env) (b.value env) := by
  change a.value env+(b.value env-a.value env)=max _ _
  omega

/-- A fixed expression takes the term count and cutoff fuel from any two address
expressions in the calling header. A guarded scan can reuse this capacity for each row. -/
def reentrantQueryCapTerm {r : ℕ} (n fuel : AddressTerm r) : AddressTerm r :=
  let token := 2*(2*fuel+3)+3+n*(2*(fuel+3)+3)
  let width := 3*token+n+16
  let time := maxAddressTerm (9*(n+1)+6) (30*token+9)
  maxAddressTerm (.val fixedProxyAddressBudget) (width*width) + time

@[simp] theorem reentrantQueryCapTerm_value {r : ℕ} (n fuel : AddressTerm r) (env : Fin r → ℕ) :
    (reentrantQueryCapTerm n fuel).value env = reentrantQueryCap (n.value env) (fuel.value env) := by
  change (maxAddressTerm _ _).value env + (maxAddressTerm _ _).value env = _
  rw [maxAddressTerm_value,maxAddressTerm_value]
  simp only [reentrantQueryCap,preparedProxyRawSpan,preparedTokenBudget,proxyQuerySteps,AddressTerm.value,
    AddressOp.value,pow_two]
  rfl

end Compression
end LinearProgramming
end Optimization
end OAI

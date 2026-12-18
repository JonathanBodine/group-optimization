import Mathlib.Computability.Primrec.Basic
import Challenges.Model

namespace GroupOptimization.GroupConstrainedIP

open GroupSFM.Machine

/-- Claims 9.D and 12.B. An executed request runs the indicated integer program on
its arguments. The request may also carry a tag identifying the program. Charge one
call, movement of the request and reply, and the entire computation of the answer. -/
def chargedCall (solve : ICode) (args : Value → Value → Prop)
    (request : Value) (cost : Cost) (reply : Value) :=
  ∃ x t, args request x ∧ IExec solve x t reply ∧ t.calls = 0 ∧
    cost = Cost.join (.answer request reply) t

/-- Claims 9.D and 12.B. Count requests along the actual execution, including loops
and only the branches taken. As in Runs, only the bit bound uses numerical widths.
Claim 9.D allows a coefficient for each fixed group. Claim 12.B uses the default. -/
def CountedRuns (q : ICode) (call : Value → Cost → Value → Prop)
    (limit d e s : ℕ) (input : Value) (accept : Value → Prop) (coeff : ℕ := 1) :=
  IWithRequests call q input fun t out ↦
    t.calls ≤ limit ∧ t.time ≤ coeff * (s+2)^d ∧ t.bits ≤ coeff * (s+input.width+2)^e ∧ accept out

/-- Claim 9.D. The caller's degrees depend on the original order bound m, the deletion
bound κ and the degrees of the supplied algorithm for smaller groups. -/
structure CellParameters where
  orderBound : ℕ
  deletionBound : ℕ
  recursiveTimeDegree : ℕ
  recursiveWidthDegree : ℕ

/-- Claim 9.D. Computability uses the ordinary product encoding of the four parameters. -/
instance : Primcodable CellParameters :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ × ℕ)
    { toFun := fun a ↦
        (a.orderBound, a.deletionBound, a.recursiveTimeDegree, a.recursiveWidthDegree)
      invFun := fun (m, κ, time, width) ↦ ⟨m, κ, time, width⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end GroupOptimization.GroupConstrainedIP

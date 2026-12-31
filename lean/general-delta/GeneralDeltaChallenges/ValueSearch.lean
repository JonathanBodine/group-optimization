import GeneralDeltaChallenges.Threshold
import GeneralDeltaChallenges.Penalty
import Mathlib.Data.Nat.Size

/-! # Integer threshold search on an exact gain fiber

An alternative value step before the bit recovery of f3643ab20b20508c.
A query above every possible cost detects infeasibility. Otherwise the
two endpoints bracket the largest valid lower bound. The run records
actual queries in chronological order.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N : ℕ} (test : ℤ → Bool)

/-- Search an interval with an accepted left endpoint and a rejected
right endpoint. Stop as soon as there is no interior integer. -/
def valueSteps : ℕ → ℤ → ℤ → ℤ × List ℤ
  | 0, lo, _ => (lo, [])
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      let result := if test mid then valueSteps fuel mid hi else valueSteps fuel lo mid
      (result.1, mid :: result.2)
    else (lo, [])

def bestRun (c : Fin N → ℤ) : Option ℤ × List ℤ :=
  let m := norm c
  if test (m + 1) then (none, [m + 1]) else
    let result := valueSteps test (2 * m.natAbs).size (-m) (m + 1)
    (some result.1, (m + 1) :: result.2)

def bestValue (c : Fin N → ℤ) : Option ℤ := (bestRun test c).1

def ValueSearch : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber N h r G)
    (I : Box N) (c : Fin N → ℤ) (test : ℤ → Bool),
    (∀ V, test V = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) →
    (bestRun test c).2.length ≤ (2 * (norm c).natAbs).size + 1 ∧
    (bestValue test c = none ↔ ¬ ∃ x, P.Exact I x) ∧
    (∀ v, bestValue test c = some v →
      (∀ x, P.Exact I x → v ≤ c ⬝ᵥ x) ∧ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ v)

end GroupOptimization.GeneralDeltaIP.Gain

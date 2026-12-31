import GeneralDeltaChallenges.Threshold

/-! # Recovering a binary word by pinning

The final decision-to-search step in fact f3643ab20b20508c. The decision
test is true when every exact word costs at least V + 1. The run records
the boxes tested in chronological order.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

/-- Pin at an endpoint of the current interval, retaining prior pins. -/
def Box.pinAt (I : Box N) (i : Fin N) (high : Bool) : Box N where
  lower := Function.update I.lower i (if high then I.upper i else I.lower i)
  upper := Function.update I.upper i (if high then I.upper i else I.lower i)
  bounds := by
    intro j
    by_cases e : j = i
    · subst j
      have := I.bounds i
      cases high <;> simp <;> omega
    · simpa [e] using I.bounds j

variable (test : Box N → Bool)

/-- One test of the lower endpoint per coordinate. Move to the upper
endpoint only when the lower one excludes every word within budget. -/
def pinSteps : List (Fin N) → Box N → Box N × List (Box N)
  | [], I => (I, [])
  | i :: is, I =>
    let Q := I.pinAt i false
    let next := I.pinAt i (test Q)
    let result := pinSteps is next
    (result.1, Q :: result.2)

def pinRun (I : Box N) : Option (Fin N → ℤ) × List (Box N) :=
  if test I then (none, [I]) else
    let result := pinSteps test (List.finRange N) I
    (some result.1.lower, I :: result.2)

def pin (I : Box N) : Option (Fin N → ℤ) := (pinRun test I).1

def Pinning : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber N h r G)
    (I : Box N) (c : Fin N → ℤ) (V : ℤ) (test : Box N → Bool),
    (∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x) →
    (pinRun test I).2.length ≤ N + 1 ∧
    (pin test I = none ↔ ¬ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) ∧
    (∀ x, pin test I = some x → P.Exact I x ∧ c ⬝ᵥ x ≤ V) ∧
    ((∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) → (∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) →
      ∃ x, pin test I = some x ∧ P.Exact I x ∧ c ⬝ᵥ x = V ∧
        ∀ y, P.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y)

end GroupOptimization.GeneralDeltaIP.Gain

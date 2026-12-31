import GeneralDeltaChallenges.Cutting
import GeneralDeltaChallenges.Pinning
import GeneralDeltaChallenges.ValueSearch

/-! # Exact gain pricing relative to factor optimization

A threshold query uses at most one plus the gain-box cardinality
iterations. The trace records the box and price threshold of each query.
The growth in the number of thresholds is logarithmic in the cost range.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]
  (P : Fiber N h r G) (c : Fin N → ℤ)

def Fiber.Optimal (I : Box N) : Option (Fin N → ℤ) → Prop
  | none => ¬ ∃ x, P.Exact I x
  | some x => P.Exact I x ∧ ∀ y, P.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Returns the solution or infeasibility, together with the sequence of tests. -/
def recover (f : Box N → ℤ → Bool) (I : Box N) :
    Option (Fin N → ℤ) × List (Box N × ℤ) :=
  let search := bestRun (f I) c
  let initial := search.2.map fun t ↦ (I,t)
  match search.1 with
  | none => (none,initial)
  | some v =>
    let pins := pinRun (fun J ↦ f J (v+1)) I
    (pins.1,initial ++ pins.2.map fun J ↦ (J,v+1))

abbrev Calls (N r : ℕ) := Box N → ℤ → Oracles N r

def decideAt (O : Calls N r) (M : ℕ) (I : Box N) (V : ℤ) : Bool :=
  ((O I V).run P c V ((2*N*M+1)^r + 1) []).getD false

/-- This is an oracle reduction. Factor prices are requested only for
the augmented label group. No execution time assumption is hidden in it. -/
def FiberPricing : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ)
    (M B d : ℕ) (O : Calls N r), 0 < B → 0 < d →
    (∀ i j, |P.W i j| ≤ (M : ℤ)) →
    Splits P.T P.W B → FullGains P.T P.W d →
    (∀ J V, (O J V).Valid P J (modulus r (Fintype.card G) B d) c V) →
    let f := decideAt P c O M
    let result := recover c f I
    P.Optimal c I result.1 ∧
      result.2.length ≤ (2 * (norm c).natAbs).size + N + 2 ∧
      ∀ q ∈ result.2,
        (O q.1 q.2).run P c q.2 ((2*N*M+1)^r + 1) [] = some (f q.1 q.2) ∧
          (f q.1 q.2 = true ↔ ∀ x, P.Exact q.1 x → q.2 ≤ c ⬝ᵥ x)

end GroupOptimization.GeneralDeltaIP.Gain

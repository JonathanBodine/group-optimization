module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntegerData

/-!
# Strongly polynomial execution and the outputs of Theorem 1.1
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine IP

/-- Two-way replies in Corollary 2.4, Lemma 4.6 and the graph and equation routines.
The first bit is false for rejection. The unused second field needs no numeric register. -/
def noResult : Value := .pair (.bit false) (.bit false)

/-- Successful reply in Corollary 2.4, Lemma 4.6 and the two-way optimization routines.
The first bit is true and the second component is the witness, possibly an empty vector. -/
def withResult (payload : Value) : Value := .pair (.bit true) payload

/-- Appendix J. One successful integer-machine run with dimension sum s and degree bounds
d and e. Only the width bound depends on numerical input sizes. In Theorem 1.1 the
coefficient C may depend on the fixed group independently of the computable degrees. -/
def Runs (q : ICode) (d e s : ℕ) (input : Value) (accept : Value → Prop) (C : ℕ := 1) : Prop :=
  ∃ t out, IExec q input t out ∧ t.calls = 0 ∧
    t.time ≤ C * (s + 2)^d ∧ t.bits ≤ C * (s + input.width + 2)^e ∧ accept out

/-- Theorem 1.1. The same run meets both bounds and returns a correct optimization answer. -/
def Solves {n : ℕ} (q : ICode) (d e s : ℕ) (input : Value) (correct : Answer n → Prop)
    (C : ℕ := 1) : Prop :=
  Runs q d e s input (fun out ↦ ∃ a, out = .ipAnswer a ∧ correct a) C

/-- The deterministic matrix test of Proposition 15.8 and Corollary B.2. The column count
accompanies the array so that a matrix with no rows still carries both dimensions. -/
def Tests (P : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ),
    let input := Value.pair (.idx n) (Value.integerMatrix A)
    Runs q d e (p + n) input fun out ↦ ∃ b, out = .bit b ∧ (b = true ↔ P A)

end GroupConstrainedIP

end GroupOptimization

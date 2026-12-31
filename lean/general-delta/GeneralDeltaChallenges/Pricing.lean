import GeneralDeltaChallenges.Reduction

/-! # Polynomial binary optimization under two structural promises

Research record 9e0a563e0a7abc2f(1) and the interface to 8eb034986983d9e2.
We use the equation format of Paper II. Its objective is minimized, so a
maximization reduction passes negated coefficients. The addition table,
labels, target and pins are input. The two structural witnesses are not.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pricing

open Polyhedra IP GroupConstrainedIP GroupSFM.Machine

/-- Optional pins, including a pin to one. -/
def BinaryBounds (J : Center.Data) : Prop :=
  ∀ j, (J.sys.lower j = some 0 ∧ J.sys.upper j = some 1) ∨
    (J.sys.lower j = some 0 ∧ J.sys.upper j = some 0) ∨
    (J.sys.lower j = some 1 ∧ J.sys.upper j = some 1)

/-- The equation rows must be independent. Both the cap and the binary
comparison concern their row space before imposing pins. -/
structure Eligible (D g a : ℕ) (J : Center.Data) : Prop where
  full : LinearIndependent ℚ (overQ J.sys.T).row
  cap : Cap.AtMost (Cap.rowSpace J.sys.T) D
  near : d₂ (Cap.rowSpace J.sys.T) ≤ a
  order : J.L.m ≤ g
  pins : BinaryBounds J
  integral : ∀ j, J.c.den j = 1

/-- Only the inner problem may use the width of a register in the time bound.
This matches the binary-time convention of the trimodular unit-box solver. -/
def BinarySolverAt (D g a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data, Eligible D g a J →
    Solves q d e (J.size + J.input.width) J.input J.problem.Correct

def BinarySolver : Prop :=
  ∀ D g : ℕ, 1 ≤ D → 1 ≤ g → ∀ a : ℕ, BinarySolverAt D g a

/-- A preliminary computation may determine the final answer on its own. -/
def message : Option Center.Data → Value
  | none => noResult
  | some J => withResult J.input

def reply : Option Center.Data → Value → Prop
  | none => fun v ↦ v = noResult
  | some J => fun v ↦ ∃ z, v = .ipAnswer z ∧ J.problem.Correct z

def fits (D g a b : ℕ) : Option Center.Data → Prop
  | none => True
  | some J => Eligible D g a J ∧ J.size + J.input.width ≤ b

/-- The first program asks at most one short question. The second must work
for every correct answer, using only that answer and the original input.
The size **and** width of the question are bounded in terms of dimensions
alone. The nonconstructive choice of a question is tied to the first
program's actual output. -/
def ShortReductionAt (Δ a : ℕ) : Prop :=
  ∃ (pre post : ICode) (d e d' e' k : ℕ),
    ∀ I : GeneralDeltaIP.Instance, I.Promised Δ → d₂ I.kernel ≤ a →
      ∃ Q : Option Center.Data, fits Δ Δ a ((I.m + I.n + 2)^k) Q ∧
        Runs pre d e (I.m + I.n) I.input (fun v ↦ v = message Q) ∧
        ∀ v, reply Q v → Solves post d' e' (I.m + I.n) (.pair I.input v) I.Correct

def ShortReduction : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∀ a : ℕ, ShortReductionAt Δ a

end GroupOptimization.GeneralDeltaIP.Pricing

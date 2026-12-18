module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.RowIntervals
public import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-!
# Corollary 10.4. Constraints bounded on circuit directions
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra Matrix

variable {p n : ℕ}

/-- Corollary 10.4 specializes the circuit direction of Section 10 to an integral TU
matrix T. A nonzero primitive v is a circuit direction if the rows annihilating it
have rank n − 1 over ℚ. The subtype selects exactly those rows. -/
def CircuitDirection (T : Mat ℤ p n) (v : Vec ℤ n) : Prop :=
  GroupConstrainedIP.IndexedCircuitDirection T v

namespace RowIntervalProblem

variable (I : RowIntervalProblem) (Q : AdditionalRows I.n)

/-- Corollary 10.4 bounds each wᵢ on every circuit direction of T. -/
def BoundedOnCircuitDirections (β : ℕ) : Prop :=
  ∀ i v, CircuitDirection I.T v → |(Q.w *ᵥ v) i| ≤ (β : ℤ)

/-- Corollary 10.4 gives the three outcomes of Theorem 1.1 for the intervals on
Tx and the extra forms wᵢx, with the label constraint on x. -/
def Correct : Answer I.n → Prop :=
  Outcome
    (fun x ↦ Within I.lower I.upper (I.T *ᵥ x) ∧ Q.Allows x ∧ evaluate I.L.γ x = I.L.r)
    (fun d ↦ Recedes I.lower I.upper (I.T *ᵥ d) ∧ Q.Direction d ∧ evaluate I.L.γ d = 0)
    (evaluate I.c.val)

end RowIntervalProblem
end IP

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Corollary 10.4 (Constraints bounded on circuit directions).
For full-column-rank TU T, impose intervals on Tx and up to k integral forms bounded by β on
circuit directions of T. One deterministic program gives the outputs of Theorem 1.1
in strongly polynomial time for each fixed G. The time and register-size
degrees are computable functions of |G|. -/
theorem constraintsBoundedOnCircuitDirections (k β : ℕ) :
    ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (I : RowIntervalProblem) (Q : AdditionalRows I.n),
        (I.L.G ≃+ G) → Q.count ≤ k → TotallyUnimodular I.T →
        (overQ I.T).rank = I.n → I.BoundedOnCircuitDirections Q β →
        Solves q (d I.L.m) (e I.L.m) (I.size + Q.count) (Q.input I.input) (I.Correct Q) C := by
  sorry

end GroupConstrainedIP

end GroupOptimization

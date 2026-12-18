module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.Lemmas.PrefixData

/-!
# Theorem 10.1. Ordered equations
The bounds on all prefix row spaces are promises. No certificate is supplied or required.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open Polyhedra IP GroupSFM.Machine Circuits Matrix

namespace OrderedRow

variable {k : ℕ}

/-- Theorem 10.1 clears the positive denominator only when testing wᵢx = tᵢ.
A recession direction must annihilate each added row. -/
def Correct (I : Center.Data) (rows : Fin k → OrderedRow I.n) : Answer I.n → Prop :=
  Outcome
    (fun x ↦ I.problem.Feasible x ∧
      ∀ j, ((rows j).den : ℤ) * ((rows j).w ⬝ᵥ x) = (rows j).num)
    (fun d ↦ I.sys.Recession d ∧ evaluate I.L.γ d = 0 ∧ ∀ j, (rows j).w ⬝ᵥ d = 0)
    (evaluate I.c.val)

end OrderedRow

/-- Theorem 10.1 (Ordered equations).
For fixed k and D, one program adds k ordered equations with integral rows and rational
targets to (1.1). For each fixed G it returns the outputs of Theorem 1.1 in deterministic
strongly polynomial time, with time and register-size degrees computable from |G|.
The phrase “does not verify the bounds” adds no formal condition
beyond the promise μ(row Hᵢ) ≤ D for every prefix. The trial in Lemma G.1 adds its own checks
and works equally well if the program also verifies the height bounds. -/
theorem orderedEquations (k D : ℕ) (hD : 1 ≤ D) :
    ∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (I : Center.Data) (rows : Fin k → OrderedRow I.n),
        (I.L.G ≃+ G) → TotallyUnimodular I.sys.T → OrderedRow.PrefixBounds I.sys.T rows D →
        let input := Value.pair I.input (.vec k fun j ↦ (rows j).input)
        Solves p (d I.L.m) (e I.L.m) (I.size + k) input (OrderedRow.Correct I rows) C := by
  sorry

end GroupConstrainedIP

end GroupOptimization

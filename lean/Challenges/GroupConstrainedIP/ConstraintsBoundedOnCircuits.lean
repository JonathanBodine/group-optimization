module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.RowIntervals
public import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-!
# Corollary 1.2. Additional constraints bounded on circuits
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Polyhedra

open Matrix

/-- Section 2.2 (Decomposing a displacement into circuits) and Corollary 1.2.
A circuit f of ker T is primitive and has minimal nonempty support.
Clearing denominators lets us test support minimality on integral vectors. -/
def Circuit {I J : Type} [Fintype J] (T : Matrix I J ℤ) (f : J → ℤ) : Prop :=
  GroupConstrainedIP.CircuitIn id {w | T *ᵥ w = 0} f

end Polyhedra

namespace IP.AdditionalRows

open Polyhedra Matrix

variable {p n : ℕ} (Q : AdditionalRows n)

/-- Each wᵢ in Corollary 1.2 has magnitude at most β on every circuit f of ker T. -/
def BoundedOnCircuits (T : Mat ℤ p n) (β : ℕ) : Prop :=
  ∀ i f, Circuit T f → |(Q.w *ᵥ f) i| ≤ (β : ℤ)

/-- Corollary 1.2 imposes the extra intervals on points and their homogeneous bounds
on improving directions in (1.1). -/
def Correct {G : Type} [AddCommGroup G] (P : Instance p n G) : Answer n → Prop :=
  Outcome (fun x ↦ P.Feasible x ∧ Q.Allows x)
    (fun d ↦ P.Recession d ∧ Q.Direction d ∧ evaluate P.γ d = 0) (evaluate P.c)

end IP.AdditionalRows

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Corollary 1.2 (Additional constraints bounded on circuits).
For fixed k and β, one program extends Theorem 1.1 to at most k integral forms with interval
bounds, provided each form has magnitude at most β on every circuit of ker T.
For each fixed G the program runs in strongly polynomial time. The degrees for time and
register size are computable functions of |G|. -/
theorem constraintsBoundedOnCircuits (k β : ℕ) :
    ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (I : Center.Data) (Q : AdditionalRows I.n),
        (I.L.G ≃+ G) → Q.count ≤ k → TotallyUnimodular I.sys.T →
        Q.BoundedOnCircuits I.sys.T β →
        Solves q (d I.L.m) (e I.L.m) (I.size + Q.count) (Q.input I.input)
          (Q.Correct I.problem) C := by
  sorry

end GroupConstrainedIP

end GroupOptimization

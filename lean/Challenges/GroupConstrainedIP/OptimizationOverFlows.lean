module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Lemmas.TableData

/-!
# Theorem 9.1. Optimization over flows
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine

/-- Theorem 9.1 (Optimization over flows).
For fixed G and explicit tables satisfying Definition 4.1, solve the flow problem (3.1)
in deterministic strongly polynomial time. Return a minimum-cost integral flow and the
chosen traces and labels, or report infeasibility. The program reads the group table and the degrees
for both bounds are computable functions of its order. The coefficient C may depend on G. -/
theorem optimizationOverFlows :
    ∃ (p : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      let d := time (Fintype.card G)
      let b := bits (Fintype.card G)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G)
        (P : TableGraph G n e k) (balance : Fin n → ℤ), P.Valid →
        let input := Value.pair (P.input g) (.integerVector balance)
        Runs p d b P.dimensions input (FlowOptimum g P balance) C := by
  sorry

end GroupConstrainedIP

end GroupOptimization

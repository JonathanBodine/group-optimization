module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.TableOracle

/-!
# Theorem 6.2. Minimization with tables
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM Tables GroupSFM.Machine

/-- Theorem 6.2 (Minimization with tables). One deterministic oracle program works
for every finite abelian group G given by its addition table and every d ≥ 1.
It is strongly polynomial with time and register width degrees computable in (m,d), where m = |G|.
Given explicit tables satisfying (6.1) for −f, it returns a minimizing set and
options for (6.3) or reports infeasibility. It uses at most (n+1)^(2h+1) calls
with at most h inclusions and h+1 exclusions per call, where h = β(G,d,{0}) = O(dm²). -/
theorem minimizationWithTables :
    (∃ (p : Code) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G],
      let m := Fintype.card G
      ∀ (e : Fin m ≃ G) (d : ℕ), 1 ≤ d →
      ∀ (n : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
      ∀ (labels : Fin n → G) (offset r : G) (k : ℕ) (T : Fin k → Table (Fin n) G ℚ d),
        (∀ j, (T j).Valid L) → ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
        Uncross L T (-f) →
        Solves e (depth m d) p (time (m, d)) (bits (m, d)) L labels offset r T f) ∧
    -- A single constant witnesses h(m,d) = O(d m²) on positive orders and arities.
    ∃ C : ℕ, ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → depth m d ≤ C * d * m ^ 2 := by
  sorry

end GroupOptimization.CongruencySubmodular

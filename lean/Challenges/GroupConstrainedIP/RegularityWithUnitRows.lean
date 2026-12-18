module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntervalOptimization
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Theorem 13.1. Regularity with unit rows after deletions of bounded rank
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

/-- Theorem 13.1 (Regularity with unit rows after deletions of bounded rank).
Suppose all square minors have magnitude at most Δ, the deleted columns J have rank at most h,
and the deleted rows R restricted to the retained columns have rank at most k. If adjoining
unit rows to the remaining matrix gives a regular row matroid, solve the labelled problem
with intervals on x and Ax in deterministic strongly polynomial time without knowing J or R. -/
theorem regularityWithUnitRows (Δ h k : ℕ) (_hΔ : 1 ≤ Δ) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → AllMinors A Δ → Near.RegularDeletion A h k →
        Solves q d e (p + n + L.m) (boxInput L c A l u l' u') (BoxOptimum L c A l u l' u') := by
  sorry

end GroupConstrainedIP

end GroupOptimization

module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.MinorSets
public import Challenges.GroupConstrainedIP.Lemmas.RowData

/-!
# Theorem 15.6. A restriction on rank-order minors
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- Theorem 15.6 (A restriction on rank-order minors).
For fixed G, optimize over integral intervals on Ax in deterministic strongly polynomial time if
the rank-order minors have gcd one and lie in one allowed S(a). The promise includes rows with
vacuous bounds. No parameter is supplied. -/
theorem rankOrderMinorsRestriction :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → Primitive A → RankOrderPromise A →
        Solves q d e (p + n + L.m) (rowInput L c A l' u')
          (RowAnswer L c A l' u') := by
  sorry

end GroupConstrainedIP
end GroupOptimization

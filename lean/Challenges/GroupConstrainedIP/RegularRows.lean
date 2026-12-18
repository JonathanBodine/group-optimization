module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.InequalityData
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Theorem 1.5. Integer programming with a regular row matroid
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra Matrix

variable {p n : ℕ}

/-- In Theorem 1.5 the deleted rows have rank at most k. Only the complement needs a regular
representation. -/
def RegularAfter (A : Mat ℤ p n) (k : ℕ) : Prop :=
  ∃ O : Finset (Fin p), ((overQ A).submatrix (Subtype.val : O → Fin p) id).rank ≤ k ∧
    Regular.RegularRows ((overQ A).submatrix (Subtype.val : ↥(Oᶜ) → Fin p) id)

end IP

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Theorem 1.5 (Integer programming with a regular row matroid).
For fixed Δ, k and G, solve (1.2) in deterministic strongly polynomial time when rank-order minors
have magnitude at most Δ and deleting rows of rank at most k leaves a regular row matroid. Neither
the deletion set nor a TU representation is supplied. -/
theorem regularRows (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ p : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : StrictIP.Data,
        (I.L.G ≃+ G) → RankMinors I.A Δ → RegularAfter I.A k →
        Solves p d e I.size I.input I.problem.Correct := by
  sorry

end GroupConstrainedIP

end GroupOptimization

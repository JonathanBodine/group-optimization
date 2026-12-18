module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.InequalityData
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Corollary 1.7. Matrices made TU by row and column deletions
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP.Inequalities

open Polyhedra

variable {p n : ℕ} {G : Type} [AddCommGroup G] (P : Inequalities p n G)

/-- Corollary 1.7 allows up to k rows and up to k columns to be removed. -/
def Deletes (k : ℕ) : Prop :=
  ∃ (R : Finset (Fin p)) (J : Finset (Fin n)),
    R.card ≤ k ∧ J.card ≤ k ∧ TotallyUnimodular (Near.restrict P.A Rᶜ Jᶜ)

end IP.Inequalities

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Corollary 1.7 (Matrices made TU by row and column deletions).
Under the all-minor bound Δ, if deleting up to k rows and up to k columns leaves a TU matrix,
solve (1.2) with variable bounds in deterministic strongly polynomial time without the deletion
sets. -/
theorem deletions (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : Center.Data, (I.L.G ≃+ G) →
        -- Each row is an inequality in (1.2). No equality flags are input.
        let P := InequalityIP.Trial.problem ⟨I, fun _ ↦ false⟩
        AllMinors P.A Δ → P.Deletes k →
        Solves q d e I.size I.input P.Correct := by
  sorry

end GroupConstrainedIP

end GroupOptimization

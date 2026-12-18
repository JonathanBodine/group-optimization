module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Monomials

/-!
# Corollary E.3. Three disjoint pairs
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Monomial

/-- Corollary E.3 (Three disjoint pairs). If E' contains three pairwise disjoint
pairs and their singletons, the family of all Φ(X) has no submodular strict sublevel
representation, even after minimization over finitely many additional bits. -/
theorem threePairs {η : ℕ} (E' : Finset (Finset (Fin η)))
    (pairs : Fin 3 → Finset (Fin η)) (disjoint : Pairwise fun i j ↦ Disjoint (pairs i) (pairs j))
    (hp : ∀ i, pairs i ∈ E' ∧ (pairs i).card = 2)
    (single : ∀ i, ∀ v ∈ pairs i, {v} ∈ E')
    (U : Type) [DecidableEq U] [Fintype U] :
    ¬ ∃ f' : Finset (Finset (Fin η)) → Finset U → ℝ, Projects E' f' := by
  sorry

end GroupOptimization.CongruencySubmodular

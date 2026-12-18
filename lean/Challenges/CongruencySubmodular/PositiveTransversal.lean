module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Theorem 1.2. Positive-set transversal
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive

/-- Theorem 1.2 (Positive-set transversal). If a normalized supermodular function is
nonpositive on zero-label members, at most 12(|G| − 1) elements meet all positive members. -/
theorem positiveTransversal (V G : Type*) [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype G] :
    TransversalBound V G (12 * (Fintype.card G - 1)) := by
  sorry

end GroupOptimization.CongruencySubmodular

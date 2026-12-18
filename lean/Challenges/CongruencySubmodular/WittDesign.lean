module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Proposition A.1. Lower bound from the Witt design
-/

@[expose] public section

noncomputable section
namespace GroupOptimization

namespace CongruencySubmodular

open Finset GroupOptimization.Positive

/-- Proposition A.1 (Lower bound from the Witt design). On 23 points some integer
supermodular F vanishes at ∅, is negative on nonempty sets of size divisible by six
and has positive sets of transversal number six. Thus Enum(5) can miss an optimum
for one cardinality congruence modulo six. -/
theorem wittDesign :
    -- V lets the points of the design retain their names.
    -- Its cardinality is fixed at 23.
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 23 ∧
      ∃ F : Finset V → ℤ,
        Supermodular univ F ∧ F ∅ = 0 ∧
        (∀ X, X ≠ ∅ → 6 ∣ X.card → F X < 0) ∧
        IsLeast {k : ℕ | ∃ P : Finset V, P.card = k ∧ ∀ X, 0 < F X → (X ∩ P).Nonempty} 6 ∧
        -- Apply the failure test of Appendix A to the set objective −F.
        ∃ r : Fin 6, EnumerationFailsModSix univ (-F) r.val := by
  sorry

end CongruencySubmodular

end GroupOptimization

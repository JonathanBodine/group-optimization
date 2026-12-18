module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.TableData

/-!
# Proposition C.4. Representing lattice homomorphisms by chains
-/

@[expose] public section

noncomputable section
namespace GroupOptimization

namespace CongruencySubmodular

open GroupOptimization.Positive

/-- Proposition C.4 (Representing lattice homomorphisms by chains). If ζ takes meets
to minima and joins to maxima, some chain has selected segment length determining ζ. -/
theorem latticeHomomorphisms {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (ζ : Finset V → ℤ) (hL : RingFamily L)
    (meet : ∀ X ∈ L, ∀ Y ∈ L, ζ (X ∩ Y) = min (ζ X) (ζ Y))
    (join : ∀ X ∈ L, ∀ Y ∈ L, ζ (X ∪ Y) = max (ζ X) (ζ Y)) :
    ∃ chain : List V, Tables.Chain L chain ∧
      ∀ X ∈ L, ∀ Y ∈ L,
        (X ∩ chain.toFinset).card = (Y ∩ chain.toFinset).card → ζ X = ζ Y := by
  sorry

end CongruencySubmodular

end GroupOptimization

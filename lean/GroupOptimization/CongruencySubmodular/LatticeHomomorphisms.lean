import GroupOptimization.Local.Observations
import GroupOptimization.CongruencySubmodular.Families
import GroupOptimization.CongruencySubmodular.Data.TableData

/-!
# Proposition C.4. Representing lattice homomorphisms by chains
-/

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
  have h : Local.Observation L ζ :=
    ⟨fun X Y hx hy ↦ meet X hx Y hy, fun X Y hx hy ↦ join X hx Y hy⟩
  obtain ⟨xs, hs⟩ := h.encode hL.closed
  refine ⟨xs, ⟨hs.distinct, hs.initial⟩, fun _ hx _ hy he ↦ ?_⟩
  exact le_antisymm ((hs.reads hx hy).mp he.le) ((hs.reads hy hx).mp he.ge)

end CongruencySubmodular

end GroupOptimization

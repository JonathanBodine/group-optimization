import GeneralDeltaIP.LaneRealization.Requests
import GeneralDeltaIP.LaneBalance.Results

/-!
# Realizing a balanced matching in a graphic table

The channel balance gives the kernel vector. The two injectivity
conditions make each of its slot readings an admissible request
with exactly the tag sum of the selected arcs.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Assembly StarRefinement

theorem realize_matching {G I A : Type} [AddCommGroup G] [Fintype I] {a k v : ℕ}
    {P : Tables I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}
    (hs : P.Shape (.graphic v D)) (h : (channels N D).Valid S) :
    ∃ z, Kernel (.graphic v D) z ∧ P.read z = transfers N S ∧
      ∀ i, (P.entry i).Request (3*(k+1)) (P.read z i) (totals N S i) := by
  obtain ⟨z, ker, eq⟩ := (kernel_iff N hs S).mp h.2.2
  refine ⟨z, ker, eq, ?_⟩
  rw [eq]
  exact Realization.requests h (by omega)

end GroupOptimization.GeneralDeltaIP.Packing.Lanes

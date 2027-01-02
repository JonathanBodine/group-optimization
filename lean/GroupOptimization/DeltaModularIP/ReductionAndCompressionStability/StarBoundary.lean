import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.6), vertex boundary in Lemma B.12. Assume `SelectedCuts H.cut t`.
If a cut keeps the stars whole and 0 < m(X) ≤ m(Xᶜ), then X has at least 2m(X)+1
boundary vertices. In the graphic case, Lemma B.12 first shows that replacing
triangles with stars preserves the orders of cuts keeping the selected sets whole. -/
theorem starBoundary [Fintype E] [Fintype T] [Fintype C] (H : Graph E T)
    (t : C → Fin 3 → E) (_dis : DisjointTriples t) (_stars : ∀ i, H.Star (t i))
    (cuts : SelectedCuts H.cut t) (X : Set E) (whole : KeepsWhole t X)
    (positive : 0 < m t X) (minority : m t X ≤ m t Xᶜ) :
    2 * m t X + 1 ≤ (H.boundary X).ncard := by
  have low := cuts X whole
  rw [min_eq_left minority, conn_eq] at low
  let G : Mark.Ends E T := ⟨H.tail, H.head⟩
  have bound : Binary.cutOrder H.cut X ≤ (H.boundary X).ncard - 1 :=
    Mark.boundaryRank G X
  omega

end GroupOptimization.DeltaModularIP.Reduction
end

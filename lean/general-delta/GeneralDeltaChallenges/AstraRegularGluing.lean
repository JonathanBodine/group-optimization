import GeneralDeltaChallenges.PathMarks

/-! # B.R, gluing trees with prescribed nearest points

Use vertex profiles in the cube of edge cuts. A tree copy is a translate
of all its vertex profiles, thus preserving each labelled edge. Projection
to its edge set records the point of the copy nearest a given vertex. -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Finset PathCube PathMarks

def Gluing : Prop :=
  ∀ {ι M : Type} [Fintype M] {r : ℕ} (J : Finset ι) (B : ι → Finset (Fin r))
    (X : ι → Finset (Bits r)) (x : ι → M → Bits r),
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) →
    (∀ i ∈ J, Shape (B i) (X i)) → (∀ i ∈ J, ∀ m, x i m ∈ X i) → compatible J x →
    ∃ (Z : Finset (Bits r)) (y : M → Bits r),
      Shape (J.biUnion B) Z ∧ (∀ m, y m ∈ Z) ∧
      ∀ i ∈ J, ∃ u, (∀ v ∈ X i, v + u ∈ Z) ∧
        ∀ m, keep (B i) (y m - (x i m + u)) = 0

end GroupOptimization.GeneralDeltaIP.Astra.Regular

import GeneralDeltaChallenges.PiercingTwo
import GeneralDeltaChallenges.TrackNetOrder

/-! # Lemma 3.22. Two-interval hitting and tracks of arbitrary lengths -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open TrackNet

variable {K V : Type} {n : K → ℕ}

/-- Remove all vertices on omitted tracks, keeping the independent
remainder. Removed vertices are isolated so that the vertex type is fixed. -/
def retained (p : ∀ a, Fin (n a + 1) → V) (U : Set K) (x : V) : Prop :=
  ∀ a, x ∈ Set.range (p a) → a ∈ U

def restrictedGraph (G : V → V → Prop) (p : ∀ a, Fin (n a + 1) → V)
    (U : Set K) (x y : V) : Prop :=
  G x y ∧ retained p U x ∧ retained p U y

/-- Only independence of the vertices outside the listed tracks and
the path-packing tests are used. In particular the tracks in the paper
need not all have the same length. -/
def TrackLayout : Prop :=
  ∀ {K V : Type} [Fintype K] [Fintype V] (G : V → V → Prop)
    (n : K → ℕ) (p : ∀ a, Fin (n a + 1) → V) (b : ℕ),
    (∀ u v, G u v → ∃ a, u ∈ Set.range (p a) ∨ v ∈ Set.range (p a)) →
    (∀ (U : Set K) (a : K), a ∈ U → ∀ i,
      capacity (restrictedGraph G p U) (early (p a) i) (late (p a) i) b) →
    ∃ g, layout G (Fintype.card K * (2*b+1)) g

/-- Both interval components in part (1) are closed, nonempty intervals. -/
def HittingLayout : Prop := Piercing.TwoOrders ∧ TrackLayout

end GroupOptimization.GeneralDeltaIP.Paper.S3

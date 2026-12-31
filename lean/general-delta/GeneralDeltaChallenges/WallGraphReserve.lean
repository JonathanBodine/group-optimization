import GeneralDeltaChallenges.WallGraphArrest

/-! # A maximal family of paths with separated tips -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def admissible (W : Drawing a b X h) {I : Type} (x : I → Tracks.Mark W.d)
    (d : ℕ) (z : Tracks.Mark W.d) :=
  inside (owner W.d z) d ∧ ∀ i, ¬ far d (owner W.d z) (owner W.d (x i))

structure Reserve (W : Drawing a b X h) (p : ℕ) where
  n : ℕ
  count : n ≤ p*p
  tip : Fin n × Bool → Tracks.Mark W.d
  path : Fin n → Set V
  support : Fin n → Set M
  spans : Spans W tip path (spacing p)
  thin : ∀ i, degree a b (support i) 2
  tied : ∀ i, Tied a b (support i) (path i)
  maximal : ∀ u v, admissible W tip (spacing p) u → admissible W tip (spacing p) v →
    ∀ S, Chord W u v S → (∀ i, Disjoint S (path i)) →
      far (spacing p) (owner W.d u) (owner W.d v)

def Saturate : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (p : ℕ),
    DeviceClique.Lacks p (graph a b) → 2*spacing p ≤ h → Nonempty (Reserve W p)

end GroupOptimization.GeneralDeltaIP.WallGraph

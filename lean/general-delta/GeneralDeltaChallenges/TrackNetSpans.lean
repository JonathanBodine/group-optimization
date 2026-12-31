import GeneralDeltaChallenges.TrackNetRoute

/-! # Thinning the spans of a family of detours -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def ThinSpans : Prop :=
  ∀ m t : ℕ, 0 < t → ∃ r : ℕ, ∀ {P : Type} [LinearOrder P] {k : ℕ}
    (x y : Fin m → Fin k → P), r ≤ k →
    ∃ e : Fin t ↪ Fin k, (∀ j, spaced (x j ∘ e) (y j ∘ e)) ∨
      ∃ (j : Fin m) (v : P), ∀ u, min (x j (e u)) (y j (e u)) ≤ v ∧
        v ≤ max (x j (e u)) (y j (e u))

def Across : Prop :=
  ∀ {R C S T K : Type} {n k b : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (U : Set K) (a : K) (D : Fin k → Set (Node K C n)) (v : Fin (n+1))
    (x y : Fin k → Fin (n+1)),
    capacity (net L U) (early (point a) v.val) (late (point a) v.val) b →
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
    (∀ u, cluster (net L U) (D u)) →
    (∀ u, point a (x u) ∈ D u ∧ point a (y u) ∈ D u) →
    (∀ u, min (x u) (y u) ≤ v ∧ v ≤ max (x u) (y u)) → k ≤ b+1

end GroupOptimization.GeneralDeltaIP.TrackNet

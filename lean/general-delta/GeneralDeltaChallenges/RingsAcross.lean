import GeneralDeltaChallenges.RingsStrip

/-! # Separating a strip of rings in the image of a contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def Across : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (U : Set V) (i j : ℕ), Graded a b H f →
    (∀ k, i ≤ k → k ≤ j → (slice f U k).Nonempty ∧ Tied a b H (slice f U k)) →
    let B := induced a b H (zone f U i j)
    ∃ L, layers (sub a B) (sub b B) (slice f U i) (slice f U j) L ∧ L.ncard = j+1-i

def Upward : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
    (U X Y : Set V) (i j w : ℕ), Graded a b H f →
    (∀ e ∈ H, a e ∈ U ∧ b e ∈ U) → i ≤ j →
    (∀ x ∈ X, f x < 2*i) → (∀ y ∈ Y, 2*j < f y) →
    let B := induced a b H (zone f U i j)
    separated (sub a B) (sub b B) (slice f U i) (slice f U j) w →
    bounded a b H X Y w

structure Layers [Fintype E] (G : Scene E V) (S : Set E)
    (u : Fin (d+1) → V) (p : Fin (m+1) → V) (f : V → ℕ) (n l : ℕ) : Prop where
  rim : G.rim ⊆ Set.range u
  low : ∀ i, 0 < i → i < n →
    (ring f i).Nonempty ∧ Tied G.a G.b (G.graph \ S) (ring f i)
  deep : Deep G.a G.b (G.graph \ S) f u p n l

def Ringed : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l s w t : ℕ}
    {G : Scene E V} {S : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
    Layers G S u p f n l → (2*s+1)*(2*w+2) < n → depth n w t ≤ l →
    Scenery.Ringed G S p t s w

end GroupOptimization.GeneralDeltaIP.Rings

import GeneralDeltaChallenges.RingsDeep

/-! # From a tight separator to the two tests with the same order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def active (G : Scene E V) (S A B P : Set E) := (G.graph \ S) \ discarded A B P

def Partition : Prop :=
  ∀ {E V I J : Type} {d i j : ℕ} (G : Scene E V) (S A B P : Set E) (p : I → V)
    (u : Fin (d+1) → V) (f : V → ℕ) (D K : Set V),
    G.rim ⊆ Set.range u → AtBarrier G.a G.b (active G S A B P) f u D K i j →
    (∀ x, p x ∉ D) → ∀ q : J → V, Injective q → Set.range q = K →
    Frontier G S p A B P D q (rest G.a G.b (active G S A B P) D)

def TransportBack : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l : ℕ}
    {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
    Deep a b H f u p n l → ∀ {D K : Set V} {i j h : ℕ} {q : Fin (h+1) → V},
    i < j → j ≤ l → AtBarrier a b H f u D K i j →
    Surface.Landing a b (outerEdges a b H f j) u D K q →
    let R := rest a b H D
    Transport.Annulus (sub a R) (sub b R) (Sum.elim q p)

def Tested : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
    (G : Scene E V) (S A B P : Set E) {f : V → ℕ} {u : Fin (d+1) → V}
    {p : Fin (m+1) → V},
    Deep G.a G.b (active G S A B P) f u p n l → G.rim ⊆ Set.range u →
    0 < n → depth n w t ≤ l →
    (∀ j, n ≤ j → j ≤ l →
      bounded G.a G.b (active G S A B P) (Set.range u) (ring f j) w) →
    Ring G S p A B P t

end GroupOptimization.GeneralDeltaIP.Rings

import GeneralDeltaChallenges.FencesApproach

/-! # A sufficient arrangement of separators and top contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

def pinned (P : ℕ → ℕ → Set V) (o : V) : Option (Grid.Vertex n) → Set V :=
  fun j ↦ Option.elim j {o} (fun i ↦ P i.1.val i.2.val)

def Pin : Prop :=
  ∀ {E V : Type} {n : ℕ} {G : Scene E V} {o : V} {P : ℕ → ℕ → Set V},
    Layout G.a G.b (Torso.ordinary G o) P n → area P n ⊆ {o}ᶜ →
    (∀ i, i ≤ n → ∃ w ∈ P i 0, Adj G.a G.b G.graph o w) →
    Model G.a G.b G.graph Cylinder.src Cylinder.dst (pinned (n := n) P o) ∧
    (⋃ i, pinned (n := n) P o i) ⊆ insert o (area P n)

structure Setup (G : Scene E V) (o : V) (X : Set V) (R : ℕ → Set V) (P : ℕ → ℕ → Set V)
    (n k : ℕ) : Prop where
  chain : Chain G.a G.b (Torso.ordinary G o) {o}ᶜ X (area P n) R (3*(n+1))
  rim : G.rim ⊆ insert o X
  width : Tiers.Square G.a G.b (Torso.ordinary G o) X k
  size : k ≤ n
  grid : Layout G.a G.b (Torso.ordinary G o) P n
  top : ∀ i, i ≤ n → ∃ w ∈ P i 0, Adj G.a G.b G.graph o w
  routes : ∃ (t : Fin (n+1) → V) (D : Fin (n+1) → Set V),
    Arrivals G.a G.b (Torso.ordinary G o) X (area P n) t D ∧
      ∀ i, t i ∈ P i.val 0

def Place : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {n k N : ℕ} {G : Scene E V} {o : V}
    {P : ℕ → ℕ → Set V} {X : Set V} {R : ℕ → Set V},
    Setup G o X R P n k → N ≤ n → Torso.Levels G N k

end GroupOptimization.GeneralDeltaIP.Fences

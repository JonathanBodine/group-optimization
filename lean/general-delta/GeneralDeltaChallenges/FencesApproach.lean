import GeneralDeltaChallenges.Fences

/-! # The last parts of disjoint approaches to a grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

structure Arrivals (a b : E → V) (H : Set E) (X Y : Set V)
    (t : Fin (n+1) → V) (P : Fin (n+1) → Set V) : Prop where
  dis : Pairwise fun i j ↦ Disjoint (P i) (P j)
  tied : ∀ i, Tied a b H (P i)
  low : ∀ i, (P i ∩ X).Nonempty
  endAt : ∀ i, t i ∈ P i ∩ Y
  last : ∀ i, P i ∩ Y ⊆ {t i}

def avoid (a b : E → V) (H : Set E) (Y T : Set V) :=
  induced a b H (Y \ T)ᶜ

def Last : Prop :=
  ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {U X Y : Set V} {f : V → ℕ}
    {n : ℕ} {t : Fin (n+1) → V} {P : Fin (n+1) → Set V},
    Levels a b H U X Y f (3*(n+1)) → Y ⊆ U → Arrivals a b H X Y t P →
    Traffic a b (induced a b (avoid a b H Y (Set.range t)) {w | 2*(n+1) ≤ f w})
      U f (Set.range t) (n+1)

def high (G : Scene E V) (f : V → ℕ) (l : ℕ) :=
  induced G.a G.b G.graph {w | l ≤ f w}

def Shore : Prop :=
  ∀ {E V : Type} [Fintype V] {G : Scene E V} {f : V → ℕ} {l : ℕ} {o : V}
    {X Y : Set V}, Levels G.a G.b (Torso.ordinary G o) {o}ᶜ X Y f l →
    ∃ (j : ℕ) (p : Fin (j+1) → V),
      Divide G (high G f l) p {w | f w < l} ∧ ∀ i, l ≤ f (p i)

def Open : Prop :=
  ∀ {E V : Type} {G : Scene E V} {f : V → ℕ} {l : ℕ} {o : V} {X Y : Set V},
    Levels G.a G.b (Torso.ordinary G o) {o}ᶜ X Y f l → ∀ T : Set V,
    let H := avoid G.a G.b (Torso.ordinary G o) Y T
    Route G.a G.b H {o}ᶜ f ∧ Rows G.a G.b H {o}ᶜ f l ∧
      (∀ e ∈ G.graph \ high G f l, e ∈ H ∨ G.a e = o ∨ G.b e = o) ∧
      vertices G.a G.b H ∩ insert o Y ⊆ T

def Wide : Prop :=
  ∀ {E V : Type} {G : Scene E V} {f : V → ℕ} {l k : ℕ} {o : V} {X Y : Set V},
    Levels G.a G.b (Torso.ordinary G o) {o}ᶜ X Y f l → 0 < l →
    Tiers.Square G.a G.b (Torso.ordinary G o) X k →
    Tiers.Square G.a G.b (Torso.ordinary G o) Y k → Torso.WideCut G (high G f l) k

end GroupOptimization.GeneralDeltaIP.Fences

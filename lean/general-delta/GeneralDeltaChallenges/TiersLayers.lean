import GeneralDeltaChallenges.TiersStack
import GeneralDeltaChallenges.TorsoRoute

/-! # From nested cycles to the cut used by the distance proof -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

def Square (a b : E → V) (H : Set E) (A : Set V) (k : ℕ) :=
  ∃ T : Grid.Vertex k → Set V, Model a b H
    (Interior.left : Grid.Edge k → Grid.Vertex k) Interior.right T ∧ ∀ i, T i ⊆ A

def Transfer : Prop :=
  ∀ {E I V : Type} {k : ℕ} {a b : E → V} {H : Set E} {l r : I → V}
    {L : Set I} {A B : Set V}, Square a b H A k → A ⊆ B →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Adj a b H x y → Adj l r L x y) →
    Square l r L B k

def Width : Prop :=
  ∀ {E V : Type} {k : ℕ} {G : Scene E V} {H S : Set E} {A B : Set V},
    H ⊆ G.graph → split G.a G.b H S A B →
    Square G.a G.b H A k → Square G.a G.b H (A ∪ B)ᶜ k → Torso.WideCut G S k

def Layers : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype F] {m l : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ}
    {n : ℕ} {y : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F},
    Witness a b H p c d q → Injective p → Stack a b H p c d q R A l →
    Height (Set.range p) R A (l+1) f →
    Set.range y = R (l+1) → Page a b H p c d q y e t (A (l+1)) →
    ∀ j, 0 < j → j ≤ l →
    let L := H \ inside c d H t e
    Rings.Deep a b L f p y j l ∧ ∀ i, 0 < i → i < j →
      (Rings.ring f i).Nonempty ∧ Tied a b L (Rings.ring f i)

def Install : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype F] [Fintype V] {m l N k : ℕ}
    {G K : Scene E V} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
    {R A : ℕ → Set V},
    total K = total G → K.a = G.a → K.b = G.b → K.graph ⊆ G.graph →
    K.rim ⊆ Set.range p → Injective p → Witness K.a K.b K.graph p c d q →
    Stack K.a K.b K.graph p c d q R A l → 2*N < l →
    Square K.a K.b K.graph (A (l+1)) k →
    Square K.a K.b K.graph (A (l+1) ∪ R (l+1))ᶜ k →
    ∃ S, Torso.WideCut G S k ∧ Rings.Placed (total G) S N

end GroupOptimization.GeneralDeltaIP.Tiers

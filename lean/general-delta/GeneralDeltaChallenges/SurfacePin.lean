import GeneralDeltaChallenges.SurfaceDelete

/-! # Suppressing contracted physical coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def independent (a b : E → V) (P : Set E) :=
  ∀ z : Bits E, ∃ x : Bits V, ∀ e ∈ P, Clique.cuts a b x e = z e

def separate (g : V → V) (p : I → V) (y : J → V) :=
  Set.InjOn g (Set.range p ∪ Set.range y)

def PinLaw : Prop :=
  ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V) (H P : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (g : V → V),
    P ⊆ H → Identify a b P g →
    ∀ z s t, balanced (g ∘ a) (g ∘ b) (H \ P) (g ∘ p) (g ∘ y) z s t ↔
      ∃ w, balanced a b H p y w s t ∧ ∀ e ∈ H \ P, w e = z e

def PinFlat : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
    ∀ {P : Set E} {g : V → V}, P ⊆ H → Identify a b P g →
    independent a b P → separate g p y →
    ∀ x (f : Bits F),
    (∀ e ∈ H \ P, incident (g ∘ a) (g ∘ b) x e → f (c e) = f (d e)) →
    ∀ e ∈ H, incident (g ∘ a) (g ∘ b) x e → f (c e) = f (d e)

def Pin : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
    ∀ {P : Set E} {g : V → V}, P ⊆ H → Identify a b P g →
    independent a b P → separate g p y →
      MapData (g ∘ a) (g ∘ b) (H \ P) (g ∘ p) (g ∘ y) c d q r

end GroupOptimization.GeneralDeltaIP.Surface

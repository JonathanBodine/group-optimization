import GeneralDeltaChallenges.SurfacePin
import GeneralDeltaChallenges.ExteriorGroup

/-! # Removing isolated contacts from the outer boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def clear (a b : E → V) (H : Set E) (p : Fin (m+1) → V) (y : I → V)
    (j : Fin (k+1) ↪o Fin (m+1)) :=
  Injective p ∧ ∀ i ∉ Set.range j, p i ∉ vertices a b H ∪ Set.range y

def Extend : Prop :=
  ∀ {E V : Type} [Fintype E] {m n k : ℕ} (a b : E → V) (H : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (j : Fin (k+1) ↪o Fin (m+1)),
    ∀ z s t, balanced a b H (p ∘ j) y z s t →
    ∃ w, balanced a b H p y z w t ∧ w ∘ j = s

def Reduce : Prop :=
  ∀ {E V : Type} [Fintype E] {m n k : ℕ} (a b : E → V) (H : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (j : Fin (k+1) ↪o Fin (m+1)),
    clear a b H p y j → ∀ z s t, balanced a b H p y z s t →
    balanced a b H (p ∘ j) y z (s ∘ j) t

def Shrink : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
    ∀ {k : ℕ} (j : Fin (k+1) ↪o Fin (m+1)),
    clear a b H p y j → MapData a b H (p ∘ j) y c d (q ∘ j) r

end GroupOptimization.GeneralDeltaIP.Surface

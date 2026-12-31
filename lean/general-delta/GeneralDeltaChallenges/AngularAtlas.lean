import GeneralDeltaChallenges.Angular

/-! # Face potentials in an annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def incident (a b : E → V) (x : V) (e : E) := a e = x ∨ b e = x

def uniform (a b : E → V) (c d : E → F) (x : V) (f : Bits F) (z : ZMod 2) :=
  ∀ e, incident a b x e → f (c e) = z ∧ f (d e) = z

structure Atlas [Fintype E] [Fintype V] [Fintype F] (a b : E → V)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (c d : E → F)
    (q : Fin (m+1) → F) (r : Fin (n+1) → F) : Prop where
  sphere : Sphere (starts a (Sum.elim p y)) (ends b (Sum.elim p y) (after m) (after n))
    (faces c (Sum.elim q r)) (caps _ _ d)
  fan : ∀ (x : V) (f : Bits F), (∀ e, incident a b x e → f (c e) = f (d e)) →
    ∃ z, uniform a b c d x f z ∧ ∀ j, p j = x → f (q j) = z

def fence (a b : E → V) (c d : E → F) (q : I → F) (r : J → F) (R : Set V) :=
  ∃ f : Bits F, f ∘ q = 1 ∧ f ∘ r = 0 ∧ Inside a b (Clique.cuts c d f) R

def OpenFace : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    ∀ i j k (z w : Bits E), Sends a b z (p i) (y j) →
      Sends a b w (p (after m i)) (y k) →
      ∃ f : Bits F, f ∘ q = Pi.single i 1 ∧ Clique.cuts c d f = z + w

def CloseFace : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    ∀ i (f : Bits F), f ∘ q = Pi.single i 1 → f ∘ r = 0 →
    Sends a b (Clique.cuts c d f) (p i) (p (after m i))

end GroupOptimization.GeneralDeltaIP.Angular

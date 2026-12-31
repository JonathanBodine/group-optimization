import GeneralDeltaChallenges.Carve

/-! # Parity and incidence after cutting a disk along a cycle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

def test [Fintype E] (a b : E → V) (K : Set E) (p : Fin m → V) (y : Fin (n+1) → V)
    (z : Bits E) (s : Bits (Fin m)) (r : Bits (Fin (n+1))) :=
  ∀ x : Bits V, Surface.word a b K x ⬝ᵥ z + (rim p x s + rim y x r) = 0

def Part : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F},
    Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
    ∀ u (f : Bits F), test a b (side c d H t u) p y
      (Clique.cuts c d f) (flag t u f ∘ q) (f ∘ lip c d t e u)

def Extend : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F},
    Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
    ∀ u z s r, test a b (side c d H t u) p y z s r → (u ≠ 0 → s = 0) →
      ∃ (f : Bits F) (w : ZMod 2), (∀ i ∈ side c d H t u, Clique.cuts c d f i = z i) ∧
        f ∘ q = s ∧ ∀ i, f (lip c d t e u i) + w = r i

def Local : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F},
    Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
    Disjoint (Set.range p) (Set.range y) →
    (∀ u, adjacent a b (side c d H t u) y c d (lip c d t e u)) ∧
      Surface.star a b (side c d H t 0) c d p q

structure Weak [Fintype E] (a b : E → V) (H : Set E) (p : Fin m → V)
    (c d : E → F) (q : Fin m → F) : Prop where
  law : ∀ z s, Faces.cycle a b H p z s → sides c d H q z s
  around : adjacent a b H p c d q

def Cut : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F},
    Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
    Disjoint (Set.range p) (Set.range y) →
    Witness a b (side c d H t 1) y c d (lip c d t e 1) ∧
    Weak a b (side c d H t 0) y c d (lip c d t e 0) ∧
    Surface.MapData a b (side c d H t 0) p y c d q (lip c d t e 0)

def Avoid : Prop :=
  ∀ {E V F : Type} [Fintype E] {m : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F}, Weak a b H p c d q →
    Torso.Uncrossed a b H Set.univ p

end GroupOptimization.GeneralDeltaIP.Carve

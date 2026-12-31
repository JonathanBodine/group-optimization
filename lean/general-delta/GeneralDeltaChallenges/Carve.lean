import GeneralDeltaChallenges.FacesRetained
import GeneralDeltaChallenges.SurfaceDisk

/-! # Simple cycles and the two classes of dual faces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

structure Loop (a b : E → V) (H : Set E) (y : Fin (n+1) → V)
    (e : Fin (n+1) → E) : Prop where
  points : Injective y
  labels : Injective e
  sub : Set.range e ⊆ H
  join : ∀ i, Interior.join a b (e i) (y i) (y (finRotate _ i))

structure Color (c d : E → F) (H : Set E) (q : Fin m → F)
    (e : Fin (n+1) → E) (t : Bits F) : Prop where
  base : t ∘ q = 0
  cross : ∀ i ∈ H, t (c i) ≠ t (d i) ↔ i ∈ Set.range e

def side (c d : E → F) (H : Set E) (t : Bits F) (u : ZMod 2) :=
  {i ∈ H | t (c i) = u ∧ t (d i) = u}

def lip (c d : E → F) (t : Bits F) (e : Fin (n+1) → E) (u : ZMod 2) (i : Fin (n+1)) :=
  if t (c (e i)) = u then c (e i) else d (e i)

def flag (t : Bits F) (u : ZMod 2) (f : Bits F) : Bits F :=
  fun j ↦ if t j = u then f j else 0

def Rotate : Prop :=
  ∀ n, after n = finRotate (n+1)

def LabelSum : Prop :=
  ∀ {E V : Type} [Fintype E] {n : ℕ} {a b : E → V} {H : Set E}
    {y : Fin (n+1) → V} {e : Fin (n+1) → E}, Loop a b H y e → ∀ (x : Bits V) (z : Bits E),
    Surface.word a b (Set.range e) x ⬝ᵥ z = rim y x (z ∘ e)

def Paint : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V} {e : Fin (n+1) → E},
    Witness a b H p c d q → Loop a b H y e → ∃ t, Color c d H q e t

def Outside : Prop :=
  ∀ {E V F : Type} [Fintype E] {m : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F}, Witness a b H p c d q →
    Torso.Uncrossed a b H Set.univ p

def Cover : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin m → V} {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F},
    adjacent a b H p c d q → Loop a b H y e → Color c d H q e t →
    ∃ f : V → ZMod 2, (∀ v ∈ Set.range p, v ∉ Set.range y → f v = 0) ∧
      (∀ v ∉ Set.range y, ∀ i ∈ H, incident a b v i → t (c i) = f v ∧ t (d i) = f v) ∧
      ∀ S, Tied a b H S → Disjoint S (Set.range y) →
        ∀ v ∈ S, ∀ w ∈ S, f v = f w

end GroupOptimization.GeneralDeltaIP.Carve

import GeneralDeltaChallenges.CarvePart

/-! # Restoring the edges along the new boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

def AddRim : Prop :=
  ∀ {E V F : Type} [Fintype E] {n : ℕ} {a b : E → V} {K H : Set E}
    {c d : E → F} {q : Fin (n+1) → F} {y : Fin (n+1) → V} {e : Fin (n+1) → E},
    Loop a b H y e → Weak a b K y c d q → Disjoint K (Set.range e) →
    ∃ l r : E → F ⊕ Fin (n+1), Weak a b (K ∪ Set.range e) y l r Sum.inr

def Order : Prop :=
  ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
    {e : Fin (n+1) → E} {t : Bits F},
    Witness a b H p c d q → Loop a b H y e → Color c d H q e t →
    Disjoint (Set.range p) (Set.range y) →
    ∀ u, DiskOrder a b (side c d H t u ∪ Set.range e) y

def complete (a b : E → V) (H : Set E) (A : Set V) :=
  {i ∈ H | a i ∈ A ∧ b i ∈ A}

def fringe (a b : E → V) (H : Set E) (A : Set V) :=
  {i ∈ H | a i ∈ A ∨ b i ∈ A}

structure Region (a b : E → V) (H : Set E) (y : Fin (n+1) → V)
    (c d : E → F) (t : Bits F) (u : ZMod 2) (A : Set V) : Prop where
  dis : Disjoint A (Set.range y)
  inc : ∀ v ∉ Set.range y, ∀ i ∈ H, incident a b v i →
    (v ∈ A ↔ t (c i) = u) ∧ t (c i) = t (d i)

def closed (y : Fin (n+1) → V) (A : Set V) := A ∪ Set.range y

def Attach : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E}
    {c d : E → F} {q : Fin m → F} {y : Fin (n+1) → V} {e : Fin (n+1) → E}
    {t : Bits F} {u : ZMod 2} {A : Set V}, Loop a b H y e → Color c d H q e t →
    Region a b H y c d t u A →
    fringe a b H A ⊆ side c d H t u ∧ side c d H t u ⊆ complete a b H (closed y A) ∧
    (∀ S, Tied a b H S → Disjoint S (Set.range y) → (S ∩ A).Nonempty → S ⊆ A) ∧
    Tied a b H (Set.range y)

end GroupOptimization.GeneralDeltaIP.Carve

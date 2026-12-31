import GeneralDeltaChallenges.RuralPeel

/-! # Rim rotation and the labels of an exposed path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def rot (p : Fin (n+1) → V) (i : Fin (n+1)) (j : Fin (n+1)) := p (j+i)

def Rotate : Prop :=
  ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
    (p : Fin (n+1) → V) (i : Fin (n+1)),
    Injective p → Uncrossed a b H A p →
    Injective (rot p i) ∧ Set.range (rot p i) = Set.range p ∧ Uncrossed a b H A (rot p i)

def simple (a b : E → V) (H : Set E) :=
  (∀ e ∈ H, a e ≠ b e) ∧ ∀ e ∈ H, ∀ d ∈ H, Interior.join a b d (a e) (b e) → e = d

structure Strip (a b : E → V) (H : Set E) (p : Fin (m+2) → V)
    (e : Fin (m+1) → E) : Prop where
  path : Injective p
  inj : Injective e
  edges : ∀ i, e i ∈ H
  across : ∀ i, Interior.join a b (e i) (p i.castSucc) (p i.succ)
  cover : H = shed a b H p ∪ Set.range e

def Labels : Prop :=
  ∀ {E V : Type} {m : ℕ} (a b : E → V) (H : Set E) (p : Fin (m+2) → V),
    simple a b H → Induced a b H p → ∃ e, Strip a b H p e

def Smaller : Prop :=
  ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V) (H : Set E) (p : Fin (m+2) → V)
    (e : Fin (m+1) → E), Strip a b H p e →
    (shed a b H p).ncard + (m+2+n) < H.ncard + (n+2)

end GroupOptimization.GeneralDeltaIP.Rural

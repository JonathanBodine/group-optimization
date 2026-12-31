import GeneralDeltaChallenges.AngularBridge

/-! # A face potential for each pair of neighboring paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def cutOut (a b : E → V) (c d : E → F) (f : Bits F) (R : Set V) :=
  {e | e ∈ internal a b R ∧ f (c e) = 1 ∧ f (d e) = 1}

def tracks {a b : E → V} {p : Fin (m+1) → V} {Y : Set V}
    (Q : Family a b p Y) (i : Fin (m+1)) := (Q.line i).used

def off (i j : Fin (m+1)) := i ≠ j ∧ after m i ≠ j

structure Sector (a b : E → V) (c d : E → F) (P : Fin (m+1) → Set V)
    (q : Fin (m+1) → F) (i : Fin (m+1)) (f : Bits F) : Prop where
  atRim : f ∘ q = Pi.single i 1
  change : ∀ e, f (c e) ≠ f (d e) →
    e ∈ internal a b (P i) ∨ e ∈ internal a b (P (after m i))
  dark : ∀ j, off i j → ∀ x ∈ P j, uniform a b c d x f 0

def Sectors : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    ∀ (Q : Family a b p (Set.range y)) i, ∃ f, Sector a b c d (tracks Q) q i f

def Crossing : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
    ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
    ∀ i f, Sector a b c d (tracks Q) q i f → i ≠ after m i →
      ∃ C, Bridge a b (cutOut a b c d f R) (tracks Q i) (tracks Q (after m i)) C

end GroupOptimization.GeneralDeltaIP.Angular

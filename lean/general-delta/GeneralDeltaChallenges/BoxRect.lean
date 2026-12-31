import GeneralDeltaChallenges.BoxBranch

/-! # Horizontal and vertical propagation inside branch sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def Ordinary (a z : E → Vertex n) := contains a z (id : Vertex n → Vertex n)

def Adjacent (v w : Vertex n) :=
  (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) ∨
  (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val))

def Consecutive (S : Set (Vertex n)) (x : Bits (Vertex n)) :=
  ∀ v ∈ S, ∀ w ∈ S, Adjacent v w → x v = x w

def AdjacentBridge : Prop :=
  ∀ {E : Type} {n : ℕ} (a z : E → Vertex n), Ordinary a z →
    ∀ v w, Adjacent v w → ∃ e, join a z e v w

def Propagate : Prop :=
  ∀ {n : ℕ} (S : Set (Vertex n)) (x : Bits (Vertex n)), Consecutive S x →
    ∀ v w : Vertex n, (v.1 = w.1 ∨ v.2 = w.2) →
      (∀ u : Vertex n, min v.1 w.1 ≤ u.1 → u.1 ≤ max v.1 w.1 →
        min v.2 w.2 ≤ u.2 → u.2 ≤ max v.2 w.2 → u ∈ S) → x v = x w

def Rectangles : Prop :=
  ∀ {E : Type} {n m : ℕ} (a z : E → Vertex n) (B : Box n m), Ordinary a z →
    Tied a z {v | B.closed v} ∧ Tied a z {v | ¬ B.between v}

end GroupOptimization.GeneralDeltaIP.BoxGrid

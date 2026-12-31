import GeneralDeltaChallenges.PerimeterSchedule

/-! # Strip rectangles and their contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

def box (s t : V → ℕ) (l r lo hi : ℕ) := {v | l ≤ s v ∧ s v ≤ r ∧ lo ≤ t v ∧ t v ≤ hi}

def layer (s : V → ℕ) (A : ℕ) := {v | s v ≤ A+4}

/-- A row meeting a mark has two possible directions of attachment.
An initial segment starting at the outside attaches on the side indicated
by f. A sufficiently wide final segment attaches in either direction. -/
def CanAttach (a z : E → V) (s t : V → ℕ) (A y : ℕ) (f : Bool) :=
  ∀ (w : Bits V) (S : Set V) (q : Bool) (v : V) (l r : ℕ),
    t v = y → l ≤ s v → s v ≤ r → 1 ≤ l → r ≤ A →
    ((l = 1 ∧ f = q) ∨ (l+1 ≤ A ∧ r = A)) →
    box s t l r y y ⊆ S → box s t 1 A (nextRow y q) (nextRow y q) ⊆ S →
    (∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e)) →
    ∃ u ∈ box s t 1 A (nextRow y q) (nextRow y q), w v = w u

structure Canvas (a z : E → V) (s t : V → ℕ) (A N : ℕ) (f : ℕ → Bool) : Prop where
  wide : 4 ≤ A
  long : 4 ≤ N
  bounds : ∀ v, 1 ≤ s v ∧ 1 ≤ t v ∧ t v ≤ N
  small : ∀ e, close 1 (s (a e)) (s (z e))
  full : ∀ x y, 2 ≤ x → x ≤ A+4 → 1 ≤ y → y ≤ N → ∃ v, s v = x ∧ t v = y
  rect : ∀ l r lo hi, 1 ≤ l → l+3 ≤ r → r ≤ A+4 → 1 ≤ lo → lo+3 ≤ hi → hi ≤ N →
    Tied a z (box s t l r lo hi)
  neighbor : ∀ y, 1 ≤ y → y < N →
    Bridge a z (box s t 1 A y y) (box s t 1 A (y+1) (y+1))
  endRow : ∀ y, 1 ≤ y → y < N →
    Bridge a z (box s t 1 A y (y+1)) (box s t (A+1) (A+4) 1 N)
  attach : ∀ y, 12 ≤ y → y+12 ≤ N → CanAttach a z s t A y (f y)

end GroupOptimization.GeneralDeltaIP.Perimeter

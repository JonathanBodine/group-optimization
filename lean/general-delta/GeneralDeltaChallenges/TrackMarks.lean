import GeneralDeltaChallenges.TrackChoices
import GeneralDeltaChallenges.TrackWall

/-! # Elementary coordinates for movable marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

abbrev Mark (D : Link r → ℕ) := Nodes (Site r) D

def owner (D : Link r → ℕ) : Mark D → Site r :=
  Sum.elim id (fun e ↦ lo r e.1)

def margin (h : ℕ) := 100*(peak h (4*h+2) + h + 10)

def inside (P : Site r) (s : ℕ) :=
  s ≤ col P ∧ col P + s ≤ 2*r ∧ s ≤ row P ∧ row P + s ≤ r

def far (s : ℕ) (P Q : Site r) := within s (col P) (row P) (col Q) (row Q)

def Clear (D : Link r → ℕ) (x : R → Mark D) (s : ℕ) :=
  (∀ i, inside (owner D (x i)) s) ∧
  Spread (col ∘ owner D ∘ x) (row ∘ owner D ∘ x) s

def leftSlot (P : Site r) := (col P)/8 + 1 - 16
def height (P : Site r) := row P - 1
def width (r : ℕ) := (2*r)/8 - 17
def count (r h : ℕ) := (r-1)/8 - peak h (4*h+2) - 1

def Enough : Prop :=
  ∀ {R : Type} (r h : ℕ) (D : Link r → ℕ) (x : R → Mark D),
    2*margin h ≤ r → Clear D x (margin h) →
      Isolated (lo r) (hi r) D x ∧
      2 ≤ r ∧ 8*(width r + 16) + 4 ≤ 2*r ∧ 2*h ≤ width r ∧
      0 < count r h ∧ 8*(count r h + peak h (4*h+2))+4 ≤ r-1 ∧
      Spread (leftSlot ∘ owner D ∘ x) (height ∘ owner D ∘ x) (peak h (4*h+2)+2) ∧
      ∀ i, let P := owner D (x i)
           2*h ≤ leftSlot P ∧ leftSlot P + 2*h + 1 ≤ width r ∧
           8*(peak h (4*h+2)+1) ≤ height P ∧ height P + 8*(peak h (4*h+2)+1) ≤ 8*count r h

/-- Each marked site switches between two consecutive columns. A marked
internal vertex has the two columns at its endpoints in either order. -/
def WallSlots : Prop :=
  ∀ {R : Type} [Fintype R] (r : ℕ) (D : Link r → ℕ) (x : R → Mark D),
    2 ≤ r → 8*(width r + 16)+4 ≤ 2*r → Clear D x 160 →
    (∀ i, leftSlot (owner D (x i)) + 1 ≤ width r) →
    ∃ X : (R → Bool) → Site r → ℕ,
      (∀ b, Mesh (lo r) (hi r) (width r) (r-1) (X b) height) ∧
      MatchEnds (lo r) (hi r) D x X (fun i b ↦ leftSlot (owner D (x i)) + if b then 0 else 1)

end GroupOptimization.GeneralDeltaIP.Tracks

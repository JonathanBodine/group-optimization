import GeneralDeltaChallenges.PerimeterSide
import GeneralDeltaChallenges.PerimeterEnds
import GeneralDeltaChallenges.PerimeterOrder

/-! # Using the outer layers along one side of a wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

def AtWall : Prop :=
  ∀ (r A : ℕ) (e : Side) (D : Link r → ℕ) (x : Mark D),
    4 ≤ A → A+10 ≤ r → depth e (owner D x) + 2 ≤ A →
      AtEnd (depth e) (along e) A (lo r) (hi r) D x (along e (owner D x))

def Isolate : Prop :=
  ∀ {J : Type} (r : ℕ) (e : Side) (D : Link r → ℕ) (x : PairIndex J → Mark D),
    Schedule (length r e) (along e ∘ owner D ∘ x) → Isolated (lo r) (hi r) D x

def Place : Prop :=
  ∀ {J : Type} (r A : ℕ) (e : Side) (D : Link r → ℕ) (x : PairIndex J → Mark D),
    4 ≤ A → A+10 ≤ r → Schedule (length r e) (along e ∘ owner D ∘ x) →
    (∀ i, depth e (owner D (x i)) + 2 ≤ A) →
      ∃ S ⊆ fringe D (A+6), Painted (source (lo r) D) (target (hi r) D) S x

def Accommodate : Prop :=
  ∀ {J : Type} (r A h : ℕ) (e : Side) (D : Link r → ℕ) (X : Set (Mark D))
    (x : PairIndex J → Mark D), 4 ≤ A → A+10 ≤ r → 2*guarding h (A+6) ≤ r →
    (∀ v ∈ X, inside (owner D v) (guarding h (A+6))) →
    Apart (owner D) (far (guarding h (A+6))) X →
    Schedule (length r e) (along e ∘ owner D ∘ x) →
    (∀ i, depth e (owner D (x i)) + 2 ≤ A) →
      Border (source (lo r) D) (target (hi r) D) X x h

end GroupOptimization.GeneralDeltaIP.Perimeter

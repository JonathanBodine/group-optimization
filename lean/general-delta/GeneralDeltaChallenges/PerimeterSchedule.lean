import GeneralDeltaChallenges.TrackLiftPaint

/-! # Separated pairs of marked positions in a strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

def Schedule (N : ℕ) (u : PairIndex J → ℕ) :=
  (∀ i, 12 ≤ u (i,false) ∧ u (i,false) + 12 ≤ u (i,true) ∧ u (i,true) + 12 ≤ N) ∧
  ∀ i j, i ≠ j → u (i,true) + 12 ≤ u (j,false) ∨ u (j,true) + 12 ≤ u (i,false)

def start (u : PairIndex J → ℕ) (i : PairIndex J) :=
  u (i.1,false) + if i.2 then 5 else 1

def stop (u : PairIndex J → ℕ) (i : PairIndex J) :=
  if i.2 then u i - 1 else u i + 4

def body (u : PairIndex J → ℕ) (i : PairIndex J) (t : ℕ) :=
  start u i ≤ t ∧ t ≤ stop u i

def extent (u : PairIndex J → ℕ) (i : PairIndex J) (t : ℕ) := t = u i ∨ body u i t

def openRow (u : PairIndex J → ℕ) (t : ℕ) := ∀ i, ¬ extent u i t

def nextRow (t : ℕ) (up : Bool) := if up then t+1 else t-1

def Lengths : Prop :=
  ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u →
    ∀ i, 12 ≤ u i ∧ u i + 12 ≤ N ∧ 1 ≤ start u i ∧ start u i + 3 ≤ stop u i ∧
      stop u i ≤ N ∧ ¬ body u i (u i) ∧ body u i (nextRow (u i) (!i.2)) ∧
      openRow u (nextRow (u i) i.2)

def Unique : Prop :=
  ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u →
    ∀ i j t, extent u i t → extent u j t → i = j

def OpenInterval : Prop :=
  ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u → 4 ≤ N →
    ∀ t, 1 ≤ t → t ≤ N → openRow u t →
      ∃ l, 1 ≤ l ∧ l ≤ t ∧ t ≤ l+3 ∧ l+3 ≤ N ∧ ∀ y, l ≤ y → y ≤ l+3 → openRow u y

end GroupOptimization.GeneralDeltaIP.Perimeter

import GeneralDeltaChallenges.BoxTiles

/-! # A rectangular array of edges jumping over chosen rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

structure Bands (n p : ℕ) where
  lo : Fin p → ℕ
  hi : Fin p → ℕ
  order : ∀ i, lo i ≤ hi i
  valid : ∀ i, hi i ≤ n
  apart : ∀ i j, i < j → hi i < lo j

def Bands.In {p : ℕ} (B : Bands n p) (i : Fin p) (x : Fin (n+1)) :=
  B.lo i ≤ x.val ∧ x.val ≤ B.hi i

variable {p : ℕ}

def Stops (R : Bands n p) (h : Fin p → Fin (n+1)) :=
  ∀ i, R.lo i < (h i).val ∧ (h i).val < R.hi i

def Jumps (a z : E → Vertex n) (R C : Bands n p) (h : Fin p → Fin (n+1)) :=
  ∀ i j, ∃ v w e, join a z e v w ∧ R.In i v.1 ∧ R.In i w.1 ∧
    C.In j v.2 ∧ C.In j w.2 ∧ v.1 < h i ∧ h i < w.1

def Skip : Prop :=
  ∀ {n : ℕ} (S : Set (Fin (n+1))) (x : Bits (Fin (n+1))), 0 ∉ S →
    (∀ i j, i ∉ S → j ∉ S → i.val + 1 = j.val → x i = x j) →
    (∀ k ∈ S, ∃ i j, i < k ∧ k < j ∧ x i = x j ∧
      ∀ l ∈ S, i ≤ l → l ≤ j → l = k) → ∀ i ∉ S, x i = x 0

def rail (C : Bands n p) (h : Fin p → Fin (n+1)) (j : Fin p) :=
  {v : Vertex n | v.1 ∉ Set.range h ∧ C.In j v.2}

def RailConnected : Prop :=
  ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
    (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
    ∀ j, Tied a z (rail C h j)

def Crossing : Prop :=
  ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
    (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
    HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p)

end GroupOptimization.GeneralDeltaIP.BoxGrid

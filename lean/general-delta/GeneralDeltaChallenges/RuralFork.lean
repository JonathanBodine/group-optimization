import GeneralDeltaChallenges.RuralTheta

/-! # The open side of an exposed path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def hits (a b : E → V) (H : Set E) (S : Set V) (x : V) :=
  ∃ y ∈ S, Adj a b H y x

def reaches (a b : E → V) (H : Set E) (A B W : Set V) :=
  ∃ R, B ⊆ R ∧ R ⊆ A ∧ Tied a b H R ∧ (R ∩ W).Nonempty

def FirstHit : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (D W S T : Set V),
    Feeds a b H D W → S ⊆ D → S.Nonempty → Tied a b H S → Disjoint S T →
    ¬ reaches a b H (D \ T) S W →
    ∃ R, S ⊆ R ∧ R ⊆ D \ T ∧ Tied a b H R ∧ ∃ y ∈ T, hits a b H R y

def OneExit : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (D W S T : Set V),
    Feeds a b H D W → S ⊆ D → T ⊆ D → S.Nonempty → T.Nonempty →
    Tied a b H S → Tied a b H T → Disjoint S T →
    reaches a b H (D \ T) S W ∨ reaches a b H (D \ S) T W

def SplitExit : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (W T : Set V) (x : V),
    Tied a b H T → x ∉ T → hits a b H T x → (T ∩ W).Nonempty →
    ∃ B ⊆ T, Tied a b H B ∧ hits a b H B x ∧ (B ∩ W).Nonempty ∧
      ∀ y ∈ B, ∃ L ⊆ B, ∃ R ⊆ B, Disjoint L R ∧ y ∈ R ∧ (R ∩ W).Nonempty ∧
        Tied a b H R ∧ Tied a b H (insert x L) ∧ Tied a b H (insert y (insert x L))

structure Fork (a b : E → V) (H : Set E) (D W : Set V) (x y z : V)
    (S T : Set V) : Prop where
  first : S ⊆ D
  second : T ⊆ D
  apart : Disjoint S T
  tied : Tied a b H S
  connected : Tied a b H T
  left : hits a b H S x
  right : hits a b H S z
  middle : hits a b H T y
  exits : (T ∩ W).Nonempty

end GroupOptimization.GeneralDeltaIP.Rural

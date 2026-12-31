import GeneralDeltaChallenges.TableChart

/-! # Optimal witnesses on disjoint groups of marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCluster

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut

variable {E I W J : Type} {U : Space E} {p : I → E} {P S T A B X Y : Set E}
    {k m n : ℕ} {s : W → Set E} {L D : Set W} {i : W} {f : Chart I E}

/-- One mark per cluster in total. Only clusters in L can be on the left. -/
def Allowed (s : W → Set E) (L : Set W) (S T : Set E) :=
  S ⊆ ⋃ i ∈ L, s i ∧ T ⊆ ⋃ i, s i ∧ Disjoint S T ∧
    ∀ i, ((S ∪ T) ∩ s i).ncard ≤ 1

structure Layout (P : Set E) (s : W → Set E) : Prop where
  privateMarks : Disjoint P (⋃ i, s i)
  apart : ∀ i j, i ≠ j → Disjoint (s i) (s j)

def touched (s : W → Set E) (S T : Set E) := {i | ((S ∪ T) ∩ s i).Nonempty}

def group (s : W → Set E) (L D : Set W) (i : W) :=
  if i ∈ L \ D then s i else ∅

def right (s : W → Set E) (L D : Set W) :=
  ⋃ i ∈ (L ∪ D)ᶜ, s i

def Bounded (U : Space E) (P : Set E) (s : W → Set E) (L : Set W) (k : ℕ) :=
  ∀ S T H m, Allowed s L S T → S.ncard = m → T.ncard = m → Shows U P S T m H → m ≤ k

def Select : Prop :=
  ∀ {E W : Type} [Fintype E] (U : Space E) (P : Set E) (s : W → Set E)
    (L : Set W) (k : ℕ), Spans U P → Bounded U P s L k →
      ∃ S T m, Record U P (Allowed s L) S T m ∧ m ≤ k

def Count : Prop :=
  ∀ {E W : Type} [Fintype E] [Fintype W] (P S T : Set E) (s : W → Set E),
    Layout P s → (touched s S T).ncard ≤ S.ncard + T.ncard

def Enlarge : Prop :=
  ∀ {E W : Type} [Fintype E] (U : Space E) (P S T : Set E)
    (s : W → Set E) (L : Set W) (m : ℕ),
    Spans U P → Layout P s → Record U P (Allowed s L) S T m →
      let D := touched s S T
      TableCut.Family U P S T (right s L D) m (group s L D)

end GroupOptimization.GeneralDeltaIP.TableCluster

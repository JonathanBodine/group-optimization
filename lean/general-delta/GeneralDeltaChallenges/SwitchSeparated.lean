import GeneralDeltaChallenges.SwitchBorder
import GeneralDeltaChallenges.SwitchExposure

/-! # Separating the two geometric cases from the reading argument -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def Border (a z : E → V) (X : Set V) (x : PairIndex J → V) (h : ℕ) :=
  ∃ (F W : Type) (_ : Fintype F) (_ : Fintype W)
    (l r : F → W) (o : W) (q : V → W) (u : Bits (PairIndex J) → V → W ⊕ PairIndex J),
    Fixed q X ∧ Mobile l r (q '' X) h ∧ scheme a z l r o q x u

def Flexible (a z : E → V) (X Y : Set V) (h n s : ℕ) :=
  (∃ Z ⊆ Y, n < Set.ncard Z ∧ Mobile a z (X ∪ Z) h) ∨
    ∃ x : PairIndex (Fin s) → V, Injective x ∧ Set.range x ⊆ Y ∧ Border a z X x h

def BorderBound : Prop :=
  ∀ m h k, SparseLimit m h k →
    ∀ {I E V J : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype J] (a z : E → V)
      (A : I → Bits V) (X Y : Set V) (x : PairIndex J → V), Even A →
      ¬ HasMinor (system a z A) (Clique.gradient m) →
      LinearIndependent (ZMod 2) (restrictions A X) →
      LinearIndependent (ZMod 2) (restrictions A Y) → Fintype.card I = Y.ncard →
      Injective x → Set.range x ⊆ Y → Border a z X x h → Fintype.card J ≤ 4*k

def InsideBound : Prop :=
  ∀ m h n, DistinctLimit m h n →
    ∀ {I E V : Type} [Fintype I] [Fintype E] [Fintype V] (a z : E → V)
      (A : I → Bits V) (X Y Z : Set V), Even A →
      ¬ HasMinor (system a z A) (Clique.gradient m) →
      LinearIndependent (ZMod 2) (restrictions A X) →
      LinearIndependent (ZMod 2) (restrictions A Y) → Fintype.card I = Y.ncard →
      Disjoint X Y → Z ⊆ Y → Mobile a z (X ∪ Z) h → Z.ncard ≤ n

open PotentialTable TableEdit TableCut

def Obstruction (m h n s : ℕ) :=
  ∀ {F V E : Type} [Fintype F] [Fintype V] [Fintype E] (a z : E → V)
    (T : Relations.Rel F V) (X Y : Set V) (H : Set (F ⊕ V)),
    Faithful T → EvenMarks T → ¬ HasMinor (display a z T) (Clique.gradient m) →
    Disjoint X Y → Shows T (physical F V) (Sum.inr '' X) (Sum.inr '' Y) Y.ncard H →
      ¬ Flexible a z X Y h n s

def Obstruct : Prop := ∀ m, ∃ h n s, Obstruction m h n s

end GroupOptimization.GeneralDeltaIP.Switch

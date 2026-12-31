import GeneralDeltaChallenges.StripUnique

/-! # Changing the pin set while preserving all terminal readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

def leftOver (H V P : Set I) := (H \ P) ∪ (V ∩ P)

def improves (H V P P' : Set I) := leftOver H V P' ⊂ leftOver H V P

def optimal (U : Space I) (S H V P : Set I) :=
  P ⊆ H ∪ V ∧ ∀ D ⊆ H ∪ V, response U D S = response U P S → ¬improves H V P D

def ChoosePins : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (S H V P : Set I), P ⊆ H ∪ V →
    ∃ C, response U C S = response U P S ∧ optimal U S H V C

def Better : Prop :=
  ∀ {I : Type} (H V P D : Set I), Disjoint H V → D ⊆ leftOver H V P →
    D ≠ V ∩ P → improves H V P ((H ∩ P) ∪ D)

def UniqueRemainder : Prop :=
  ∀ {I : Type} (U : Space I) (S H V P : Set I), Disjoint H V → optimal U S H V P →
    uniqueOn (center U (H ∩ P)) S (leftOver H V P) (V ∩ P)

def clear (U : Space I) (S H V P : Set I) :=
  project (center U (H ∩ P)) (S ∪ leftOver H V P)

def ClearWidth : Prop :=
  UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I]
    (U : Space I) (S H V P : Set I), S.ncard ≤ h → Disjoint S (H ∪ V) → Disjoint H V →
    P ⊆ H ∪ V → ∃ C, response U C S = response U P S ∧ optimal U S H V C ∧
      linearWidth (clear U S H V C) ≤ w

end GroupOptimization.GeneralDeltaIP.Strip

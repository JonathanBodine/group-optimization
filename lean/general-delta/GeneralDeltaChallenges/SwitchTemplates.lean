import GeneralDeltaChallenges.SwitchInterior

/-! # Correcting an interior array by a bounded number of template rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {S T X Y : Set V} {D : Set I} {b : I → Bits V}

def Split (A : I → Bits V) (D : Set I) (S X Y : Set V) :=
  X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
    Set.InjOn (restrictions A X) D ∧ Set.InjOn (restrictions A Y) D

def Best (A : I → Bits V) (D : Set I) (S X Y : Set V) :=
  Split A D S X Y ∧ X.ncard ≤ D.ncard ∧ Y.ncard ≤ D.ncard ∧
    ∀ D' X' Y', Split A D' S X' Y' → D'.ncard ≤ D.ncard

def Choose : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (S : Set V),
    ∃ D X Y, Best A D S X Y

def Templates : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (D : Set I)
    (S X Y : Set V), Best A D S X Y →
      ∀ i, ∃ j ∈ D, {v ∈ S \ (X ∪ Y) | A i v ≠ A j v}.ncard ≤ 1

def SmallCorrection (A : I → Bits V) (S : Set V) (k : ℕ) :=
  ∃ U : Space (↥S), finrank (ZMod 2) U ≤ k ∧
    ∀ i, ∃ x ∈ U, wt (restrictions A S i - x) ≤ 1

def Repair : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (D : Set I)
    (S X Y : Set V), Best A D S X Y → SmallCorrection A S (3*D.ncard)

def SparseLimit (m h k : ℕ) :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V)
    (A : I → Bits V) (S : Set V), Even A → Mobile a z S h →
    ¬ HasMinor (system a z A) (Clique.gradient m) → SmallCorrection A S k

def SparseBound : Prop := ∀ m, ∃ h k, SparseLimit m h k

end GroupOptimization.GeneralDeltaIP.Switch

import GeneralDeltaChallenges.MarkZones
import GeneralDeltaChallenges.MarkSites

/-! # A single group of three marks and the connected sets available to it -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

def LinkSets (G : Ends ι V) (E : Set ι) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Near G E x y

def CliqueThree (G : Ends ι V) (E : Set ι) (X : Fin 3 → Set V) : Prop :=
  ∀ j k, j ≠ k → LinkSets G E (X j) (X k)

def CenterThree (G : Ends ι V) (E : Set ι) (X : Fin 3 → Set V) (U : Set V) : Prop :=
  ∀ j, LinkSets G E (X j) U

def track {m : ℕ} (l : Fin m → V) (I : Set ℕ) : Set V :=
  {v | ∃ j : Fin m, j.val ∈ I ∧ l j = v}

/-- Mark 1 is the target. The flanking marks 0 and 2 may be used by
the exterior. E excludes the target labels of all groups. -/
structure Stage (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
    (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
    (Z : Fin 3 → Set ℕ) : Prop where
  pos : Positions 3 d m g
  line : Line G E l
  small : W.Subsingleton
  interval : ∀ j, Interval m (Z j)
  distinct : ∀ j k, j ≠ k → Disjoint (Z j) (Z k)
  room : ∀ j, track l (Z j) ⊆ R
  arms : ∀ i j, A i j ⊆ R
  joined : ∀ i j, Joined G E (A i j)
  free : ∀ i j, Disjoint (A i j) (Set.range l)
  sep : ∀ i j k h, (i,j) ≠ (k,h) → A i j ∩ A k h ⊆ W
  clear : ∀ i j, j.val < d → Disjoint (A i j) W
  common : ∀ i j, d ≤ j.val → W.Nonempty ∧ W ⊆ A i j
  endEdge : ∀ i j (h : j.val < d), ∃ v ∈ A i j,
    Near G E v (l ⟨g i j, pos.onLine i j h⟩)
  helper : ∀ i, i ≠ 1 → CliqueThree G E (A i) ∨
    ∃ U, U ⊆ R ∧ Joined G E U ∧ Disjoint U (Set.range l) ∧
      (∀ j k, Disjoint U (A j k)) ∧ CenterThree G E (A i) U

def Configuration (G : Ends ι V) (E : Set ι) (R : Set V) (B : Fin 3 → Set V) : Prop :=
  ∃ X : Fin 3 → Set V, (∀ j, B j ⊆ X j ∧ X j ⊆ R ∧ Joined G E (X j)) ∧
    (∀ j k, j ≠ k → Disjoint (X j) (X k)) ∧
    (CliqueThree G E X ∨ ∃ U, U ⊆ R ∧ Joined G E U ∧
      (∀ j, Disjoint U (X j)) ∧ CenterThree G E X U)

def TripodStep : Prop :=
  ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
    (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
    (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Tripod d g Z →
      Configuration G E R (A 1)

def ParallelStep : Prop :=
  ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
    (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
    (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Parallel d g Z →
      Configuration G E R (A 1)

def FlankedStep : Prop :=
  ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
    (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
    (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Flanked d g Z →
      Configuration G E R (A 1)

end GroupOptimization.GeneralDeltaIP.Mark

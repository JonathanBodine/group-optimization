import GeneralDeltaChallenges.PruneActive
import GeneralDeltaChallenges.GridBoundary

/-! # Retaining a large minor after eliminating the gain of a word -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

def triples (V : Space M) : Space (Fin 3 × M) where
  carrier := {x | ∀ i, (fun j ↦ x (i,j)) ∈ V}
  add_mem' := by intro x y h g i; exact V.add_mem (h i) (g i)
  zero_mem' := fun _ ↦ V.zero_mem
  smul_mem' := fun a _ h i ↦ V.smul_mem a (h i)

def Thin (U : Space E) (V : Space M) :=
  ∀ z : Bits E, ∃ T : Set E, (∃ y ∈ U, Set.EqOn y z T) ∧ HasMinor (project U T) V

def ThinMinor : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (U : Space E) (V : Space M) (X : Space I), HasMinor U V → Thin V X → Thin U X

def ThinInside : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (U : Space E) (V : Space M) (X : Space I) (S : Set E),
    HasMinor (project U S) V → Thin V X → ∀ z : Bits E,
      ∃ T ⊆ S, (∃ y ∈ U, Set.EqOn y z T) ∧ HasMinor (project U T) X

def Branches : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
    HasMinor U (triples V) → ∃ W S T : Set E,
      Disjoint W S ∧ Disjoint W T ∧ HasMinor (project U W) V ∧
      HasMinor (project (center U W) S) V ∧ HasMinor (project (center U W) T) V ∧
      ∀ y ∈ center U W, ∃ z ∈ center U W, Set.EqOn z 0 S ∧ Set.EqOn z y T

def ReturnPins : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (D T : Set E), Disjoint D T → HasMinor (project (center U D) T) V →
      HasMinor (project U (D ∪ T)) V

def StepDown : Prop :=
  ∀ {E M I J : Type} [Fintype E] [Fintype M] [Fintype I] [Fintype J]
    (U : Space E) (V : Space M) (X : Space I) (Y : Space J),
    HasMinor U (triples V) → Thin V X → Thin X Y →
    ∃ S : Set E, HasMinor (project U S) Y ∧ (Regular (project U S) ∨ tau (project U S) < tau U)

def Retain (F : ℕ → Type) [∀ n, Fintype (F n)] (R : ∀ n, Space (F n)) :=
  ∀ k m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U : Space E),
    tau U ≤ k → HasMinor U (R n) →
    ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) (R m)

def Retention : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (R : ∀ n, Space (F n)),
    (∀ m, ∃ n, HasMinor (R n) (triples (R m))) → (∀ m, ∃ n, Thin (R n) (R m)) →
    Retain F R

end GroupOptimization.GeneralDeltaIP.Prune

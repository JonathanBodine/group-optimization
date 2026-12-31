import GeneralDeltaChallenges.WingPartition

/-! # Changing private bases inside a wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι : Type}

/-- Only rows indexed by slots are used. Each is an original supported
word, normalized to read the identity on the chosen slots. -/
structure Chart (U : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) where
  slots : Set ι
  inside : slots ⊆ D
  basis : Private U D slots
  row : ι → ι → ZMod 2
  mem : ∀ i ∈ slots, row i ∈ U
  supp : ∀ i ∈ slots, support (row i) ⊆ D
  entry : ∀ i ∈ slots, ∀ j ∈ slots, row i j = if i = j then 1 else 0

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

def Chart.space (P : Chart U D) := center U P.slots

def Chart.Live (P : Chart U D) (e : ι) : Prop :=
  ∃ x ∈ P.space, x e ≠ 0

def Chart.Swap (P Q : Chart U D) (i e : ι) : Prop :=
  Q.slots = insert e (P.slots \ {i}) ∧ Q.row e = P.row i ∧
  (∀ j ∈ P.slots, j ≠ i → Q.row j = P.row j + P.row j e • P.row i) ∧
  (∀ x ∈ P.space, x + x e • P.row i ∈ Q.space) ∧
  (∀ y ∈ Q.space, ∃ x ∈ P.space, y = x + x e • P.row i)

def Exchange : Prop :=
  ∀ {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) (P : Chart B S)
    (i e : ι), i ∈ P.slots → e ∈ S → e ∉ P.slots → P.row i e = 1 →
    ∃ Q, P.Swap Q i e

end GroupOptimization.GeneralDeltaIP.Wing

import GeneralDeltaChallenges.WingPartition
import GeneralDeltaChallenges.Glue

/-! # Augmenting a projection by its three boundary directions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

abbrev Ports (ι : Type) := Fin 3 → ((ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))

def mark (D : Set ι) (g : Ports ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (D ⊕ Fin 3 → ZMod 2) where
  toFun x := Sum.elim (restrictCoords (ZMod 2) D x) (fun i ↦ g i x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

variable (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- On the projected space the three bits have the private section
as their common kernel. Their image is the entire binary even plane. -/
structure Boundary (D : Set ι) (g : Ports ι) : Prop where
  kernel : ∀ x ∈ U, (∀ i, g i x = 0) ↔ restrictCoords (ZMod 2) D x ∈ sectionSpace U D
  triangle : Triangle (U.map (mark D g)) Sum.inr

def Augments (D : Set ι) : Prop :=
  ∃ g, Boundary U D g ∧ Regular (U.map (mark D g))

def BadWing (D : Set ι) : Prop := cutOrder U D = 2 ∧ ¬ Augments U D

def TripleRegular : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
    ThreeConnected B → Active B D → Nat.card D = 3 → Augments B D

def Suppliers : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (I : Set ι), ThreeConnected B → System B P p I →
    ∀ c, BadWing B (fiber p c) → Shows (center B I) (fiber p c) (fiber p c)

end GroupOptimization.GeneralDeltaIP.Wing

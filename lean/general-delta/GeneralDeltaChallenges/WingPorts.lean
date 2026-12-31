import GeneralDeltaChallenges.WingBoundary
import GeneralDeltaChallenges.BlockBits
import GeneralDeltaChallenges.Restore

/-! # Copies of triangle readings on the original labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

/-- The form depends only on D, including outside the feasible space. -/
def Local (D : Set ι) (g : Ports ι) : Prop :=
  ∀ x y : ι → ZMod 2, (∀ i ∈ D, x i = y i) → ∀ j, g j x = g j y

def GoodPorts (U : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (g : Ports ι) : Prop :=
  Boundary U D g ∧ Local D g ∧ Regular (U.map (mark D g))

def Localize : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
    Augments B D → ∃ g, GoodPorts B D g

def packetMap (g : C → Ports ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι ⊕ C × Fin 3 → ZMod 2) where
  toFun x := Sum.elim x (fun cj ↦ g cj.1 cj.2 x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

def packet (B : Submodule (ZMod 2) (ι → ZMod 2)) (g : C → Ports ι) :=
  B.map (packetMap g)

/-- Chopping can restrict a projection or enlarge a section. The
original private words and boundary readings still suffice. -/
def Between (B W : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) : Prop :=
  project W D ≤ project B D ∧ sectionSpace B D ≤ sectionSpace W D

def OpenPorts : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B W : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C) (I J : Set ι) (g : ↥T → Ports ι),
    Pivots B p I → Disjoint J (region p T) →
    (∀ c : ↥T, GoodPorts B (fiber p c.val) (g c)) →
    (∀ c : ↥T, Between B W (fiber p c.val)) →
    Expansion (packet (center W (J ∪ (I ∩ region p T))) g) (center W J)

def CopyPorts : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (P : Set ι → Prop) (T : Finset C) (I : Set ι) (g : ↥T → Ports ι),
    System B P p I → (∀ c : ↥T, 2 ≤ Nat.card (fiber p c.val)) →
    (∀ c : ↥T, GoodPorts B (fiber p c.val) (g c)) →
    ∃ r : (↥T × Fin 3) → ι, ∀ x ∈ center B I, ∀ c : ↥T, ∀ j,
      x (r (c,j)) = g c j x

end GroupOptimization.GeneralDeltaIP.Wing

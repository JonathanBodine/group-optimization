import GeneralDeltaChallenges.Scenery

/-! # Independent readings on pieces with at most three nodes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

structure Pieces (E C V : Type) where
  tag : E → C
  a : E → V
  b : E → V
  nodes : C → Set V
  root : C → V
  mem : ∀ c, root c ∈ nodes c
  small : ∀ c, (nodes c).ncard ≤ 3

def Joined (D : Pieces E C V) :=
  ∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
    ∃ T, Tied D.a D.b (D.tag ⁻¹' {c}) T ∧ T ∩ D.nodes c = {x,y}

abbrev Port (D : Pieces E C V) :=
  {p : C × V // p.2 ∈ D.nodes p.1 ∧ p.2 ≠ D.root p.1}

def owner (D : Pieces E C V) (i : Port D) := i.val.1

def physical (D : Pieces E C V) (h : C → Bits V) : Bits E :=
  fun e ↦ h (D.tag e) (D.a e) + h (D.tag e) (D.b e)

def input (D : Pieces E C V) (h : C → Bits V) : Bits (Port D) :=
  fun i ↦ h i.val.1 i.val.2 + h i.val.1 (D.root i.val.1)

def both (D : Pieces E C V) : (C → Bits V) →ₗ[ZMod 2] Bits (E ⊕ Port D) where
  toFun h := Sum.elim (physical D h) (input D h)
  map_add' x y := by
    funext i
    cases i <;> simp [physical, input] <;> abel
  map_smul' c x := by
    funext i
    cases i <;> simp [physical, input, mul_add]

def display (D : Pieces E C V) := LinearMap.range (both D)

def read (D : Pieces E C V) (c : C) (x : V) : Form (Port D) :=
  if h : x ∈ D.nodes c ∧ x ≠ D.root c then LinearMap.proj ⟨(c,x),h⟩ else 0

def pair (D : Pieces E C V) (c : C) (x y : V) := read D c x + read D c y

def Relatives : Prop :=
  ∀ {E C V : Type} (D : Pieces E C V),
    (∀ z : Bits (Port D), input D (fun c x ↦ read D c x z) = z) ∧
    (∀ c, ∀ x ∈ D.nodes c, ∀ h : C → Bits V,
      read D c x (input D h) = h c x + h c (D.root c)) ∧
    (∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, ∀ h : C → Bits V,
      pair D c x y (input D h) = h c x + h c y)

def Product : Prop :=
  ∀ {E C V : Type} [Fintype V] (D : Pieces E C V), Inputs D.tag (owner D) (display D)

def Attain : Prop :=
  ∀ {E C V : Type} (D : Pieces E C V) (P : Set E) (z : Bits (Port D)),
    z ∈ attainable (display D) P ↔
    ∃ h, input D h = z ∧ ∀ e ∈ P, h (D.tag e) (D.a e) = h (D.tag e) (D.b e)

end GroupOptimization.GeneralDeltaIP.Flaps

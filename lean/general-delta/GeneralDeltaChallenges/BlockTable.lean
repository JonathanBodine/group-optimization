import GeneralDeltaChallenges.BlockBits

/-! # The exterior table of a free family of order-one blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {T : Finset C}

abbrev Bits (ι : Type) (T : Finset C) :=
  ↥T → ((ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))

def readBits (f : Bits ι T) : (ι → ZMod 2) →ₗ[ZMod 2] (↥T → ZMod 2) :=
  LinearMap.pi f

/-- Entries in I are private slots on the exterior. -/
def outside (p : ι → C) (T : Finset C) (I : Set ι) : Set ι :=
  (region p T)ᶜ \ I

/-- The table encodes the exterior once the private exterior coordinates
are cleared. One original block at a time can be lifted with all other
blocks of T zero. -/
structure Table (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (T : Finset C)
    (f : Bits ι T) (I : Set ι)
    (E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)) : Prop where
  ext : I ⊆ (region p T)ᶜ
  inj : Injective E
  read : ∀ x ∈ center B I, ∀ i : outside p T I, E (readBits f x) i = x i
  lift : ∀ c : ↥T, ∀ x ∈ B, ∃ y ∈ center B I, ∀ i ∈ region p T,
    y i = if p i = c.val then x i else 0

def BuildTable : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C) (f : Bits ι T), Free B p T →
    (∀ c : ↥T, Bit B (fiber p c.val) (f c)) → ∃ I E, Table B p T f I E

/-- Subtracting the final reference column makes the diagonal nonzero
and kills each entry from a later row. No common-bit thinning is needed. -/
structure Stair {X Y : Type} {n : ℕ}
    (E : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2)) (a : Fin n → X)
    (b : Fin n → Y) (r : Y) : Prop where
  rows : Injective a
  cols : Injective b
  last : ∀ i, b i ≠ r
  step : ∀ i, ∀ x : X → ZMod 2,
    (∀ c, x c ≠ 0 → ∃ j, i ≤ j ∧ a j = c) →
      E x (b i) - E x r = x (a i)

def Staircase : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ)
    (E : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2)),
    Injective E → 2 ^ (n - 1) < Fintype.card X →
    ∃ (a : Fin n → X) (b : Fin n → Y) (r : Y), Stair E a b r

def TableBound : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C) (f : Bits ι T) (I E) (n : ℕ)
    (a : Fin n → ↥T) (b : Fin n → outside p T I) (r : outside p T I),
    Table B p T f I E → Stair E a b r →
    (∀ c : ↥T, Bit B (fiber p c.val) (f c)) →
    (∀ c : ↥T, ¬ Regular (B.map (label (fiber p c.val) (f c)))) →
    n ≤ Flag.nonregularity B + 1

end GroupOptimization.GeneralDeltaIP.Block

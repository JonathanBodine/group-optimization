import GeneralDeltaChallenges.Models
import GeneralDeltaChallenges.FlagInternal

/-! # Private coordinates in a partition of a binary space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- I may include slots in other blocks. This condition concerns only
its intersection with D. The inputs x specify arbitrary slot values. -/
def Private (D I : Set ι) : Prop :=
  ∀ x : ι → ZMod 2, ∃! z, z ∈ U ∧ support z ⊆ D ∧ ∀ i ∈ D ∩ I, z i = x i

/-- The pins remain on the original ground set as zero coordinates. -/
def center (I : Set ι) := U ⊓ LinearMap.ker (restrictCoords (ZMod 2) I)

def fiber (p : ι → C) (c : C) : Set ι := p ⁻¹' {c}

def Whole (p : ι → C) (S : Set ι) : Prop :=
  ∀ ⦃i j⦄, p i = p j → i ∈ S → j ∈ S

def Pivots (p : ι → C) (I : Set ι) : Prop :=
  ∀ c, Private U (fiber p c) I

def Partition (P : Set ι → Prop) (h : ℕ) (p : ι → C) : Prop :=
  ∀ c, cutOrder U (fiber p c) ≤ h ∧ P (fiber p c)

/-- A set of distinct nonzero column directions spanning by repetitions
and zero insertion only. -/
structure Simplifies (R : Set ι) : Prop where
  live : ∀ i ∈ R, ∃ x ∈ U, x i ≠ 0
  distinct : ∀ i ∈ R, ∀ j ∈ R, (∀ x ∈ U, x i = x j) → i = j
  cover : ∀ i, (∀ x ∈ U, x i = 0) ∨ ∃ j ∈ R, ∀ x ∈ U, x i = x j

def Choose : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
    ∃ I, I ⊆ D ∧ Private B D I

def Clear : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I S : Set ι), Pivots B p I → Whole p S →
    finrank (ZMod 2) (project (center B I) S) + Nat.card ↥(S ∩ I) =
      finrank (ZMod 2) (project B S) ∧ cutOrder (center B I) S = cutOrder B S

def Simplify : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (I : Set ι),
    (∃ R, Simplifies (center B I) R) ∧
    ∀ R, Simplifies (center B I) R →
      regularDistance (project (center B I) R) = regularDistance (center B I) ∧
      HasMinor B (project (center B I) R)

end GroupOptimization.GeneralDeltaIP.Block

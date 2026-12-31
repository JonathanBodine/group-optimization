import GeneralDeltaChallenges.RelationLiteral

/-! # Pins and disjoint subset sums on the marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {J M : Type}

def Blocks (P : J → Set M) :=
  (∀ j, (P j).Nonempty) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

def sums [Fintype M] (P : J → Set M) : Bits M →ₗ[ZMod 2] Bits J :=
  LinearMap.pi fun j ↦ parity (P j)

def PinBlock : Prop :=
  ∀ {M : Type} [Fintype M] (U : Space M) (F : Set M), Generated U →
    (∀ a ∈ F, ∀ b ∈ F, pair a b ∈ U) → Generated (U ⊓ LinearMap.ker (parity F))

def BlockSums : Prop :=
  ∀ {M J : Type} [Fintype M] [Fintype J] (P : J → Set M), Blocks P →
    Surjective (sums P) ∧ ∀ U : Space J, Generated (U.comap (sums P)) ↔ Generated U

end GroupOptimization.GeneralDeltaIP.Relations

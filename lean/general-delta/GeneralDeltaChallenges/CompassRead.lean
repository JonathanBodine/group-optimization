import GeneralDeltaChallenges.PartialDeviceAlign
import GeneralDeltaChallenges.CliqueSpanning

/-! # Interior potentials and translation-invariant readings at the boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

def Visible (U : Space E) (i : J → E) (a b : J → V) (B : Set V) :=
  copies U i = LinearMap.range (cuts a b) ∧
  ∀ u : Bits V, (∀ v ∈ B, u v = 0) →
    ∃ x ∈ U, x ∘ i = cuts a b u ∧ ∀ e ∉ Set.range i, x e = 0

def Reads (U : Space E) (i : J → E) (a b : J → V) (B : Set V) :=
  ∃ (r : Bits V →ₗ[ZMod 2] Bits E) (K : Space E),
    U = LinearMap.range r ⊔ K ∧ (∀ u, r u ∘ i = cuts a b u) ∧ (∀ x ∈ K, x ∘ i = 0) ∧
    ∀ (u : Bits V) (c : ZMod 2), (∀ v ∈ B, u v = c) → ∀ e ∉ Set.range i, r u e = 0

def Readings : Prop :=
  ∀ {E J V : Type} [Fintype E] [Fintype J] [Fintype V]
    (U : Space E) (i : J → E) (a b : J → V) (B : Set V),
    Visible U i a b B ↔ Reads U i a b B

def ground (U : Space E) (i : J → E) (a b : J → V) (D : Set V) :=
  U ⊓ ((Block.center ⊤ D).map (cuts a b)).comap (read (ZMod 2) i)

def GroundCost : Prop :=
  ∀ {E J V : Type} [Fintype E] [Fintype J] [Fintype V]
    (U : Space E) (i : J → E) (a b : J → V) (D : Set V),
    copies U i ≤ LinearMap.range (cuts a b) → distance U (ground U i a b D) ≤ D.ncard

end GroupOptimization.GeneralDeltaIP.Compass

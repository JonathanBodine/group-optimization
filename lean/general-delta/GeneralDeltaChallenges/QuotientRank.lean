import GeneralDeltaChallenges.QuotientList
import GeneralDeltaChallenges.GridConnect
import GeneralDeltaChallenges.DeviceClip

/-! # Transfer of rank and independence on unions of whole blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

open Mark Grid

def Rank : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    Shows U t s f → ∀ A : Set C,
    rk U (t ⁻¹' A) = rk (U.map f) (s ⁻¹' A) + rk (pieces U t) (t ⁻¹' A)

def PrivateRank : Prop :=
  ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C),
    Clique.Independent U t → ∀ A B : Set C,
    rk U (t ⁻¹' A) + rk U (t ⁻¹' B) =
      rk U (t ⁻¹' (A ∪ B)) + rk U (t ⁻¹' (A ∩ B))

def Same (t : E → C) (s : M → C) (U : Space E) (Z : Space M) :=
  ∀ A B : Set C, Disjoint A B →
    overlap U (t ⁻¹' A) (t ⁻¹' B) = overlap Z (s ⁻¹' A) (s ⁻¹' B)

def Both : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    Shows U t s f → Same t s U (U.map f) ∧ Same t s (dual U) (dual (U.map f))

def Order : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    Shows U t s f → ∀ A : Set C, cutOrder U (t ⁻¹' A) = cutOrder (U.map f) (s ⁻¹' A)

end GroupOptimization.GeneralDeltaIP.QuotientDevice

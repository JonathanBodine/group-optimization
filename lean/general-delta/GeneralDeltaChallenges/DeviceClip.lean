import GeneralDeltaChallenges.DeviceNear

/-! # Tracking the projections of small cuts across two compressions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

def clipped (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (B : Set E) (A : Set M) :=
  project ((U.map (keep B)).map f) A

def ClipCost : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ (A : Set M) (B : Set C),
    Assigns (U.map f) A (s ⁻¹' B) →
    distance (project (U.map f) A) (clipped U f (t ⁻¹' B) A) ≤ cutOrder (U.map f) A

def ClipSize : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ (A : Set M) (B : Set C),
    finrank (ZMod 2) (clipped U f (t ⁻¹' B) A) ≤ finrank (ZMod 2) (project U (t ⁻¹' B))

def ClipRank : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ (A : Set M) (B : Set C) b,
    Tight (project U (t ⁻¹' B)) b → Near (clipped U f (t ⁻¹' B) A) b

def OnCuts (K : ∀ {I : Type} [Fintype I], Space I → ℕ → Prop)
    [Fintype E] (U : Space E) (g : ℕ → ℕ) :=
  ∀ S : Set E, K (project U S) (g (cutOrder U S)) ∨ K (project U Sᶜ) (g (cutOrder U S))

def SizeToRank : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ g, Monotone g → Minimum.Controlled U g →
    OnCuts (@Tight) (U.map f) (fun w ↦ g w + w)

def RankToNear : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ g, Monotone g → OnCuts (@Tight) U g →
    OnCuts (fun V b ↦ Near V b) (U.map f) (fun w ↦ g w + w)

end GroupOptimization.GeneralDeltaIP.Device

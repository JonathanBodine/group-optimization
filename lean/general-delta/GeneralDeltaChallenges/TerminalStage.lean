import GeneralDeltaChallenges.TerminalCore

/-! # Choosing a minimum space of sums in the graphic core -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C J M V R : Type}

def piece (X : Space E) (c : E → J) (j : J) := center X (c ⁻¹' {j})ᶜ

structure Stage (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R)
    (X : Space E) (c : E → J) : Prop where
  contains : A ≤ X
  refines : Refines c p
  split : Clique.Independent X c
  small : ∀ j, finrank (ZMod 2) ((piece X c j).map g) ≤ 2

def Least (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) :=
  ∀ {J : Type} [Fintype J] (Y : Space E) (c : E → J), Stage A p g Y c → Y ≤ X → X ≤ Y

def Pick : Prop :=
  ∀ {E C R : Type} [Fintype E] [Fintype C] [Fintype R]
    (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R),
    ∃ (X : Space E) (c : E → E), Stage A p g X c ∧ Least A p g X ∧
      ∀ i, Component X (c ⁻¹' {c i})

abbrev Marker (X : Space E) (c : E → J) := Σ j, ↥(piece X c j)

def load [Fintype E] [Fintype J] (X : Space E) (c : E → J) :
    Bits (Marker X c) →ₗ[ZMod 2] Bits E :=
  ∑ a : Marker X c, (LinearMap.proj a : Bits (Marker X c) →ₗ[ZMod 2] ZMod 2).smulRight a.2.val

def ThinBoundary : Prop :=
  ∀ {E C J R : Type} [Fintype E] [Fintype C] [Fintype J] [Fintype R]
    (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) (c : E → J),
    Stage A p g X c → Least A p g X → Clique.Independent A p →
      Rigid (A.comap (load X c)) (g.comp (load X c))

def MarkerPairs : Prop :=
  ∀ {E C J M R : Type} [Fintype E] [Fintype C] [Fintype J] [Fintype M] [Fintype R]
    (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) (c : E → J)
    (f : Bits E →ₗ[ZMod 2] Bits M), Stage A p g X c →
    (∀ i, Component X (c ⁻¹' {c i})) → LinearMap.ker g = A ⊓ LinearMap.ker f →
    Pair.Mapping A f → Pair.Mapping (A.comap (load X c)) (f.comp (load X c))

def MarkerCells : Prop :=
  ∀ {E C J M R : Type} [Fintype E] [Fintype C] [Fintype J] [Fintype M] [Fintype R]
    (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R) (X : Space E) (c : E → J)
    (f : Bits E →ₗ[ZMod 2] Bits M), Stage A p g X c →
    ∀ {V : Type} [Fintype V] (h : Bits (Marker X c) →ₗ[ZMod 2] Bits (M ⊕ V)),
    Renders (A.comap (load X c)) (f.comp (load X c)) h →
    (∀ e, Simple (h (Pi.single e 1))) →
    ∃ u : Bits E →ₗ[ZMod 2] Bits (M ⊕ V),
      (∀ x z, x ∈ X ∧ u x = terminal M V z ↔ x ∈ A ∧ f x = z) ∧ Pair.Cells X c u

def Extending : Prop :=
  ∀ {E C M : Type} [Fintype E] [Fintype C] [Fintype M]
    (tag : E → C) (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    4 ≤ Fintype.card M → Clique.Independent A tag → Pair.Mapping A f →
    ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (c : E → J)
      (X : Space E) (u : Bits E →ₗ[ZMod 2] Bits (M ⊕ V)),
      Refines c tag ∧ (∀ x z, x ∈ X ∧ u x = terminal M V z ↔ x ∈ A ∧ f x = z) ∧
      Pair.Cells X c u

def Preserve : Prop := GraphicCore → Extending

def Decompose : Prop := GraphicCore → Clique.Triangle

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaChallenges.DeviceFrame
import GeneralDeltaChallenges.WingPartition

/-! # The center of a partition and the readings seen in each block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

/-- The interface allows one center reading to be seen by several blocks.
A word can be removed on a block while keeping every reading precisely
when all the readings seen in that block vanish. -/
structure View (U : Space E) (Z : Space M) (p : E → C)
    (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  image : U.map f = Z
  cover : ∀ j, ∃ c, j ∈ q c
  remove : ∀ x ∈ U, ∀ c, Set.EqOn (f x) 0 (q c) ↔
    (fiber p c).indicator x ∈ U ⊓ LinearMap.ker f

def seen (q : C → Set M) (A : Set C) : Set M := {i | ∃ c ∈ A, i ∈ q c}

def ports (U : Space E) (D R : Set E) : Set R :=
  {j | ∀ x ∈ U, Set.EqOn x 0 D → x j.val = 0}

def units (M : Type) (i : M) : Set M := {i}

def ViewCenter : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C) (D R : Set E),
    Pivots U p D → Simplifies (center U D) R →
      ∃ f, View U (project (center U D) R) p
        (fun c ↦ ports (center U D) (fiber p c) R) f

def WholeView : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ x ∈ U, ∀ A : Set C,
      Set.EqOn (f x) 0 (seen q A) ↔ (p ⁻¹' A).indicator x ∈ U ⊓ LinearMap.ker f

def ViewOrder : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ A : Set C,
      cutOrder U (p ⁻¹' A) ≤ finrank (ZMod 2) (project Z (seen q A))

def UnitOrder : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (Z : Space M)
    (p : E → M) (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p (units M) f →
    ∀ A : Set M, cutOrder U (p ⁻¹' A) ≤ cutOrder Z A

def PortRank : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (D R : Set E), Simplifies U R →
    finrank (ZMod 2) (project (project U R) (ports U D R)) ≤
      finrank (ZMod 2) (project U D)

def PortShape : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (D R : Set E), Simplifies U R →
    finrank (ZMod 2) (project U D) ≤ 2 →
    (finrank (ZMod 2) (project U D) ≤ 1 ∨ Wing.Shows U D Set.univ) →
    Device.Shape (project U R) (ports U D R)

end GroupOptimization.GeneralDeltaIP.Focus

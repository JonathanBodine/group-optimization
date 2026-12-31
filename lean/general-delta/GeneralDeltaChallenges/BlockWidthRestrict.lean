import GeneralDeltaChallenges.BlockWidthLift
import GeneralDeltaChallenges.QuotientPieces

/-! # Layout transfer inside an arbitrary subcollection of cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

def within (s : M → C) (X : Set C) := s ∘ (Subtype.val : ↥(s ⁻¹' X) → M)

def WithinCut : Prop :=
  ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C) (X A : Set C),
    cutOrder (project U (t ⁻¹' X)) (within t X ⁻¹' A) =
      overlap U (t ⁻¹' (X ∩ A)) (t ⁻¹' (X ∩ Aᶜ))

def WithinCells : Prop :=
  ∀ {M C : Type} (V : Space M) (s : M → C) (X : Set C),
    (∀ i, Shape V (fiber s i)) → ∀ i, Shape (project V (s ⁻¹' X)) (fiber (within s X) i)

def WithinSize : Prop :=
  ∀ {E C : Type} [Fintype E] (t : E → C) (X : Set C) (b : ℕ),
    (∀ i ∈ X, (fiber t i).ncard ≤ b) → Bound (within t X) b

def Restrict : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (V : Space M) (t : E → C) (s : M → C) (X : Set C) (b : ℕ),
    (∀ i ∈ X, (fiber t i).ncard ≤ b) → QuotientDevice.Same t s U V →
    (∀ i, Shape V (fiber s i)) →
      branchWidth (project U (t ⁻¹' X)) ≤ b + 3 * branchWidth (project V (s ⁻¹' X))

def OnPieces : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    QuotientDevice.Clean U t → QuotientDevice.Shows U t s f → ∀ X : Set C, ∀ b,
    (∀ i ∈ X, (fiber t i).ncard ≤ b) →
      branchWidth (project U (t ⁻¹' X)) ≤ b + 3 * branchWidth (project (U.map f) (s ⁻¹' X))

end GroupOptimization.GeneralDeltaIP.BlockWidth

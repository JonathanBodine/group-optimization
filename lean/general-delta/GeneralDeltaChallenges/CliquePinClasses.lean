import GeneralDeltaChallenges.CliqueScalar
import GeneralDeltaChallenges.CliqueSpanning

/-! # Identifying contacts by pinned private words -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def pinTrace (A : Space E) (P : Set E) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  (center A Pᶜ).map f

def Identifies (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) (i j : M) : Prop :=
  ∃ c : C, ∃ x ∈ A, support x ⊆ P ∩ (tag ⁻¹' {c}) ∧ f x = pair i j

structure Classes [Fintype M] (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) (p : M → M) : Prop where
  ker : LinearMap.ker (collapse p) = pinTrace A P f
  same : ∀ i j, p i = p j ↔ pair i j ∈ pinTrace A P f
  connected : ∀ i j, p i = p j → Relation.ReflTransGen (Identifies A P tag f) i j

def PinClasses : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (A : Space E) (P : Set E)
    (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    Pair.Cells A tag f → ∃ p, Classes A P tag f p

/-- One edge label, cancelled in its private space using only pins of
the same cell. -/
def LocalWord (A : Space E) (P : Set E) (tag : E → C) (q : E) (w : Bits E) : Prop :=
  w ∈ A ∧ w q = 1 ∧ support w ⊆ (insert q P) ∩ (tag ⁻¹' {tag q})

def EdgeWords : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] (W A : Space E) (P : Set E)
    (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (n : ℕ) (q : Edge n → E),
    3 ≤ n → dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f →
    Specified W q P → Injective (tag ∘ q) →
    ∃ (w : Edge n → Bits E) (a b : Edge n → M), ∀ e,
      LocalWord A P tag (q e) (w e) ∧ a e ≠ b e ∧ f (w e) = pair (a e) (b e)

def IdentifyClique : Prop :=
  ∀ {M : Type} [Fintype M] (n : ℕ) (a b : Edge n → M), 5 ≤ n →
    LinearMap.range (cuts a b) = gradient n →
    ∃ r : Fin n → M, Injective r ∧ ∀ e, pair (a e) (b e) = pair (r e.val.1) (r e.val.2)

end GroupOptimization.GeneralDeltaIP.Clique

import GeneralDeltaChallenges.CliquePinClasses
import GeneralDeltaChallenges.CliqueRainbow

/-! # The marked clique after identifying all pin pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def Reads [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (x : Bits E) (y : Bits M) := ∀ z ∈ A, z ⬝ᵥ x = f z ⬝ᵥ y

def ReadPins : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A W : Space E) (P : Set E)
    (f : Bits E →ₗ[ZMod 2] Bits M), dual W = A ⊓ LinearMap.ker f →
    (∀ x ∈ center W P, ∃ y ∈ dual (pinTrace A P f), Reads A f x y) ∧
    (∀ y ∈ dual (pinTrace A P f), ∃ x ∈ center W P, Reads A f x y)

def ClassGraph : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] (A W : Space E) (P : Set E)
    (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (p : M → M)
    (n : ℕ) (q : Edge n → E) (w : Edge n → Bits E) (a b : Edge n → M),
    dual W = A ⊓ LinearMap.ker f → Classes A P tag f p → Specified W q P →
    (∀ e, LocalWord A P tag (q e) (w e) ∧ a e ≠ b e ∧ f (w e) = pair (a e) (b e)) →
    LinearMap.range (cuts (p ∘ a) (p ∘ b)) = gradient n

/-- Keep a distinct identification class for each original vertex, with
the actual public pair for each marked label oriented to its endpoints. -/
structure ClassModel [Fintype M] (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) (q : Edge n → E) (p : M → M) (r : Fin n → M) : Prop where
  classes : Classes A P tag f p
  sep : Injective (p ∘ r)
  labels : Injective (tag ∘ q)
  pairs : ∀ e, ∃ (w : Bits E) (a b : M), LocalWord A P tag (q e) w ∧ f w = pair a b ∧
    p a = p (r e.val.1) ∧ p b = p (r e.val.2)

def PinModel : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (A W : Space E) (P : Set E)
    (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (n : ℕ) (q : Edge n → E),
    5 ≤ n → dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f → Specified W q P →
    Injective (tag ∘ q) → ∃ p r, ClassModel A P tag f q p r

end GroupOptimization.GeneralDeltaIP.Clique

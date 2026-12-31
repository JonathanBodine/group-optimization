import GeneralDeltaChallenges.CliqueTriple
import GeneralDeltaChallenges.CliqueClassModel

/-! # Reading the remaining links of a private section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C R : Type} {A X U W : Space E} {S D P : Set E} {k n l : ℕ}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {tag : E → C}

def LabelRule [Fintype M] (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (r : M) :=
  let T := contacts X f
  (T.Nonempty → r ∈ T) ∧
  (∀ x ∈ X, ∑ i, f x i = 0) ∧
  ∀ i ∈ T, i ≠ r → pair r i ∈ X.map f

structure Released (X : Space E) (S : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r : M) (h : Reading M k)
    (J : Set E) (slot : M → E) : Prop where
  inside : J ⊆ S
  indep : ∀ x ∈ X, support x ⊆ J → x = 0
  link : ∀ i ∈ contacts X f, i ≠ r → slot i ∈ S ∧ slot i ∉ J ∧
    ∃ x ∈ X, support x ⊆ insert (slot i) J ∧ x (slot i) = 1 ∧
      f x = pair r i ∧ g x = h (pair r i)

def Release : Prop :=
  ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k : ℕ} (X : Space E)
    (S D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (r : M) (h : Reading M k), LabelRule X f r → SectionGain X S D f g h →
      ∃ J slot, Released X S f g r h J slot

def Traced [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (x : Bits E) (p : Bits M) (u : Bits (Fin k)) :=
  ∀ z ∈ A, z ⬝ᵥ x = f z ⬝ᵥ p + g z ⬝ᵥ u

def TracePins : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ} (U A : Space E) (J : Set E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
    dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
    (∀ x ∈ A, support x ⊆ J → x = 0) →
    (∀ x ∈ center U J, ∃ p u, Traced A f g x p u) ∧
    (∀ p u, ∃ x ∈ center U J, Traced A f g x p u)

end GroupOptimization.GeneralDeltaIP.Clique

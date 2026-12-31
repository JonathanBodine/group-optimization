import GeneralDeltaChallenges.CliqueComponents
import GeneralDeltaChallenges.RelationGroups

/-! # A modular clique with no small nonspanning cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E M V R : Type}

def only (S : Set E) : Space E := center ⊤ Sᶜ

def Rigid (A : Space E) (g : Bits E →ₗ[ZMod 2] Bits R) :=
  ∀ S : Set E, A ⊔ only S ≠ ⊤ →
    3 ≤ finrank (ZMod 2) (((A ⊔ only S) ⊓ only Sᶜ).map g)

def terminal (M V : Type) : Bits M →ₗ[ZMod 2] Bits (M ⊕ V) where
  toFun z := Sum.elim z 0
  map_add' _ _ := by ext (_|_) <;> simp
  map_smul' _ _ := by ext (_|_) <;> simp

def Renders (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (h : Bits E →ₗ[ZMod 2] Bits (M ⊕ V)) :=
  ∀ x z, h x = terminal M V z ↔ x ∈ A ∧ f x = z

def Simple (z : Bits M) := z = 0 ∨ ∃ a b, z = pair a b

/-- The missing complete list at the terminals is understood to be
adjoined. A test holds those columns together on the S side. -/
def GraphicCore : Prop :=
  ∀ {E M R : Type} [Fintype E] [Fintype M] [Fintype R]
    (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits R),
    4 ≤ Fintype.card M → Pair.Mapping A f → LinearMap.ker g = A ⊓ LinearMap.ker f →
    Rigid A g → ∃ (V : Type) (_ : Fintype V)
      (h : Bits E →ₗ[ZMod 2] Bits (M ⊕ V)),
      Renders A f h ∧ ∀ e, Simple (h (Pi.single e 1))

end GroupOptimization.GeneralDeltaIP.Terminal

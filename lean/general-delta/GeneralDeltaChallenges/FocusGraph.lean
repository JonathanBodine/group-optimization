import GeneralDeltaChallenges.FocusCore
import GeneralDeltaChallenges.MarkEnds

/-! # Recovering the equations when the center is a graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}

def Model (U : Space E) (p : E → C) :=
  ∃ (V : Type) (_ : Fintype V) (A : Space E) (g : Bits E →ₗ[ZMod 2] Bits V),
    U = A ⊓ LinearMap.ker g ∧ Pair.Cells A p g

def TriangleTest : Prop :=
  ∀ {M : Type} [Fintype M] (Z : Space M) (e : Fin 3 → M), InternalFour Z →
    Injective e → (∀ z ∈ Z, Device.parity e z = 0) → Triangle Z e

def GraphContacts : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (S : Set M),
    InternalFour (Mark.tension G) → Device.Shape (Mark.tension G) S →
      ∃ T : Set V, Nat.card T ≤ 3 ∧ ∀ i ∈ S, G.head i ∈ T ∧ G.tail i ∈ T

def Evaluation : Prop :=
  ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
    (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
    (f : Bits E →ₗ[ZMod 2] Bits M),
    View U (Mark.tension G) p q f →
      let A := dual (U ⊓ LinearMap.ker f)
      ∃ g : Bits E →ₗ[ZMod 2] Bits V,
        dual U = A ⊓ LinearMap.ker g ∧
        ∀ x ∈ A, ∀ y ∈ U, ∀ z : Bits V, f y = G.diff z → x ⬝ᵥ y = g x ⬝ᵥ z

def GraphModel : Prop :=
  ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
    (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
    (f : Bits E →ₗ[ZMod 2] Bits M),
    View U (Mark.tension G) p q f → (∀ c, Device.Shape (Mark.tension G) (q c)) →
    InternalFour (Mark.tension G) → Model (dual U) p

def Partitions [Fintype E] (U : Space E) (P : Set E → Prop) :=
  ∃ (C : Type) (_ : Fintype C) (p : E → C), Partition U P 2 p ∧ Model U p

def FlowModel : Prop :=
  ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
    (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
    (f : Bits E →ₗ[ZMod 2] Bits M),
    View U (dual (Mark.tension G)) p q f →
    (∀ c, Device.Shape (dual (Mark.tension G)) (q c)) →
    11 ≤ Fintype.card M → InternalFour (dual (Mark.tension G)) →
    ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) → Partitions U P

def RegularCells : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop), Regular U → Tangle U 10 P →
    Partitions U P ∨ Partitions (dual U) P

end GroupOptimization.GeneralDeltaIP.Focus

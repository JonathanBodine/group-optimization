import GeneralDeltaChallenges.FocusGraph

/-! # Independent local readings with a common linear consistency test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}
    {B : Type} {g : (C → Bits M) →ₗ[ZMod 2] Bits B}

def isolate (c : C) (z : Bits M) : C → Bits M := fun i ↦ if i = c then z else 0

def Use (q : C → Set M) (g : (C → Bits M) →ₗ[ZMod 2] Bits B) :=
  ∀ x y : C → Bits M, (∀ c, Set.EqOn (x c) (y c) (q c)) → g x = g y

def Accept (Z : Space M) (q : C → Set M) (g : (C → Bits M) →ₗ[ZMod 2] Bits B) :=
  ∀ x : C → Bits M, (∀ c, x c ∈ Z) →
    (g x = 0 ↔ ∃ z ∈ Z, ∀ c, Set.EqOn (x c) z (q c))

def Contact [Fintype B] (Z : Space M) (g : (C → Bits M) →ₗ[ZMod 2] Bits B) :=
  ∀ c, ∃ W : Set B, Nat.card W ≤ 3 ∧ ∀ z ∈ Z,
    let y := g (isolate c z)
    support y ⊆ W ∧ ∑ j, y j = 0

def Localize : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∃ (A : Space E) (r : Bits E →ₗ[ZMod 2] (C → Bits M)),
      U ≤ A ∧ Clique.Independent A p ∧
      ∀ x ∈ A, ∀ c, ∃ y ∈ U, Set.EqOn y x (fiber p c) ∧ r x c = f y

def ModelOfTest : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ {B : Type} [Fintype B] (g : (C → Bits M) →ₗ[ZMod 2] Bits B),
    Use q g → Accept Z q g → Contact Z g → Model U p

end GroupOptimization.GeneralDeltaIP.Focus

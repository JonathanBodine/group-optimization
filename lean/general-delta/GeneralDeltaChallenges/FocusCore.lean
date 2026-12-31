import GeneralDeltaChallenges.FocusView
import GeneralDeltaChallenges.BlockOne

/-! # Composing the centers at orders one and two -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

def Combined : Prop :=
  ∀ {E M I C : Type} [Fintype E] [Fintype M] [Fintype I] [Fintype C]
    (U : Space E) (Z : Space M) (X : Space I) (p : E → M) (a : M → C)
    (q : C → Set I) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits M →ₗ[ZMod 2] Bits I),
    View U Z p (units M) f → View Z X a q g → View U X (a ∘ p) q (g.comp f)

def Merge : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ {J : Type} (d : C → J),
      View U Z (d ∘ p) (fun j ↦ seen q (fiber d j)) f

def SmallUnion : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
    ∀ A : Set C, (seen q A).ncard ≤ 10 → P (p ⁻¹' A)

def Many : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) → 11 ≤ Fintype.card M

def Coalesce : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
    (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
    View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
    (∀ c, (q c).Subsingleton) →
      ∃ a : E → M, View U Z a (units M) f ∧ Tangle Z 10 (fun A ↦ P (a ⁻¹' A))

def FirstCenter : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop), Regular U → Tangle U 10 P →
    ∃ (M : Type) (_ : Fintype M) (a : E → M) (Z : Space M)
      (f : Bits E →ₗ[ZMod 2] Bits M), View U Z a (units M) f ∧
        Tangle Z 10 (fun A ↦ P (a ⁻¹' A)) ∧ ThreeConnected Z ∧ Regular Z

def SecondCenter : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop),
    Regular U → Tangle U 10 P → ThreeConnected U →
    ∃ (M : Type) (_ : Fintype M) (p : E → E) (q : E → Set M) (Z : Space M)
      (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p q f ∧ (∀ c, P (fiber p c)) ∧
        (∀ c, Device.Shape Z (q c)) ∧ 11 ≤ Fintype.card M ∧ InternalFour Z ∧ Regular Z

def Core : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop), Regular U → Tangle U 10 P →
    ∃ (M C : Type) (_ : Fintype M) (_ : Fintype C) (p : E → C) (q : C → Set M)
      (Z : Space M) (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p q f ∧
        (∀ c, P (fiber p c)) ∧ (∀ c, Device.Shape Z (q c)) ∧
        11 ≤ Fintype.card M ∧ InternalFour Z ∧ Regular Z

end GroupOptimization.GeneralDeltaIP.Focus

import GeneralDeltaChallenges.SwitchFrames
import GeneralDeltaChallenges.BoxBranch

/-! # Grounded branches and independently movable vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

def Even [Fintype V] (A : I → Bits V) := ∀ i, ∑ v, A i v = 0

def system [Fintype V] (a z : E → V) (A : I → Bits V) : Space (E ⊕ I) :=
  LinearMap.range ({
    toFun := fun u ↦ Sum.elim (diff (ZMod 2) a z u) (applyRows A u)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : Bits V →ₗ[ZMod 2] Bits (E ⊕ I))

def Star (a z : E → V) (t : V → Option J) :=
  Surjective t ∧ (∀ j, Tied a z (t ⁻¹' {j})) ∧
    ∀ j, Bridge a z (t ⁻¹' {some j}) (t ⁻¹' {none})

def grouped [Fintype V] (A : I → Bits V) (t : V → Option J) (i : I) (j : J) :=
  ∑ v, if t v = some j then A i v else 0

def Movable (a z : E → V) (x : R → V) (g : R → J) :=
  ∃ t : V → Option J, ∀ b : R → Bool, ∃ t' : V → Option J,
    Star a z t' ∧ (∀ v, v ∉ Set.range x → t' v = t v) ∧
    ∀ i, t' (x i) = if b i then some (g i) else none

def StarMinor : Prop :=
  ∀ {E V I J : Type} [Fintype V] [Fintype J] (a z : E → V) (A : I → Bits V)
    (t : V → Option J), Even A → Star a z t → HasMinor (system a z A) (frame (grouped A t))

def RowMinor : Prop :=
  ∀ {E V I R : Type} [Fintype V] (a z : E → V) (A : I → Bits V)
    (f : R → I), Injective f → HasMinor (system a z A) (system a z (A ∘ f))

def Exchange : Prop :=
  ∀ {E V I J R : Type} [Fintype V] [Fintype R] (a z : E → V) (A : I → Bits V)
    (x : R × Bool → V) (g : R → J), Injective x → Movable a z x (g ∘ Prod.fst) →
      ∃ B : I → Bits J, ∀ b : Bits R, ∃ t, Star a z t ∧
        ∀ i j, grouped A t i j = B i j +
          ∑ h, if g h = j then b h * (A i (x (h,false)) - A i (x (h,true))) else 0

abbrev Ends (p q : ℕ) := Rect p q ⊕ Rect p q

def branch (p q : ℕ) : Ends p q → Axis p q :=
  Sum.map Prod.fst Prod.snd

def both (x y : R × Bool → V) : (R ⊕ R) × Bool → V :=
  fun h ↦ Sum.elim (fun i ↦ x (i,h.2)) (fun i ↦ y (i,h.2)) h.1

def ToFrame : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (p q : ℕ) (a z : E → V)
    (A : Rect p q → Bits V) (x y : Rect p q × Bool → V),
    Even A → Units A id x → Units A id y →
    Injective (both x y) → Movable a z (both x y) (branch p q ∘ Prod.fst) →
      Freely (system a z A) p q

end GroupOptimization.GeneralDeltaIP.Switch

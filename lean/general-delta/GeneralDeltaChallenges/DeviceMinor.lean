import GeneralDeltaChallenges.DeviceExtract

/-! # Recovering the small surviving pieces of an internally four-connected minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

variable {I : Type}

/-- Labels in the same piece give distinct nonzero readings. -/
def Distinct (X : Space I) (t : I → C) :=
  (∀ i, ∃ x ∈ X, x i ≠ 0) ∧
    ∀ i j, t i = t j → (∀ x ∈ X, x i = x j) → i = j

def Simple : Prop :=
  ∀ {I : Type} [Fintype I] (X : Space I), InternalFour X →
    Distinct X (fun _ ↦ ()) ∧ ∀ x ∈ X, (support x).ncard ≤ 2 → x = 0

def LocalMap (t : I → C) (u : Bits I →ₗ[ZMod 2] Bits I) :=
  ∀ i x, (∀ j, t j = t i → x j = 0) → u x i = 0

def TurnSmall : Prop :=
  ∀ {I C : Type} [Fintype I] [Fintype C] (X K : Space I) (t : I → C),
    InternalFour X → K ≤ X → Clique.Independent K t → (∀ c, (t ⁻¹' {c}).ncard ≤ 3) →
    ∃ (T : Type) (_ : Fintype T) (r : T → Fin 3 → I), Apart r univ ∧ Free X r univ ∧
      K ≤ LinearMap.ker (turn r univ) ∧ LocalMap t (turn r univ) ∧
      Distinct (X.map (turn r univ)) t

def survive (U : Space E) (P : Set E) (l : I → E) :=
  Replication.copies (center U P) l

def privatePart (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (P : Set E) (l : I → E) :=
  survive (Y ⊓ LinearMap.ker f) P l

def ReadBack : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ {I : Type} [Fintype I] (P : Set E) (l : I → E)
    (u : Bits I →ₗ[ZMod 2] Bits I), LocalMap (t ∘ l) u →
    privatePart Y f P l ≤ LinearMap.ker u → Distinct ((survive U P l).map u) (t ∘ l) →
    ∃ (Q : Set M) (a : I → M), Injective a ∧ Disjoint Q (Set.range a) ∧
      (survive U P l).map u = survive (U.map f) Q a

def Track : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (P : Set E) (l : I → E),
    Injective l → Disjoint P (Set.range l) → ∀ S : Set E,
    let V := survive U P l
    cutOrder V (l ⁻¹' S) ≤ cutOrder U S ∧
      regularDistance V ≤ regularDistance (project U S) + cutOrder U S + (l ⁻¹' S)ᶜ.ncard

def SmallSurvival : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ {I : Type} [Fintype I] (P : Set E) (l : I → E),
    InternalFour (survive U P l) → (∀ c, ((t ∘ l) ⁻¹' {c}).ncard ≤ 3) →
    regularDistance (survive U P l) ≤ 4 * regularDistance (U.map f)

end GroupOptimization.GeneralDeltaIP.Device

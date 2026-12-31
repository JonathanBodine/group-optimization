import GeneralDeltaChallenges.SwitchStrip

/-! # Independent columns and a nonsingular choice of exterior switches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def Independent (A : I → Bits V) (x : J → V) :=
  LinearIndependent (ZMod 2) (fun j i ↦ A i (x j))

def BasisColumns : Prop :=
  ∀ {V I J : Type} [Fintype V] [Fintype I] [Fintype J] (A : I → Bits V)
    (Y : Set V) (x : J → V), LinearIndependent (ZMod 2) (restrictions A Y) →
    Fintype.card I = Y.ncard → Injective x → Set.range x ⊆ Y →
      ∃ f : J → I, Injective f ∧ Independent (A ∘ f) x

def PickSquare : Prop :=
  ∀ {I V : Type} [Fintype I] (A : I → Bits V) (x : I → V)
    (f : Bits I → (Bits I →ₗ[ZMod 2] Bits I)), Independent A x →
    (∀ b i j, f b (Pi.single j 1) i = f 0 (Pi.single j 1) i + b j * A i (x j)) →
      ∃ b, Bijective (f b)

end GroupOptimization.GeneralDeltaIP.Switch

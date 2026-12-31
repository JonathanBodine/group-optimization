import GeneralDeltaChallenges.BrickHeight
import GeneralDeltaChallenges.CompassRoute
import GeneralDeltaChallenges.DeviceCliqueLimit

/-! # The pieces of a graphic quotient near an embedded wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

open PartialDevice Device

def free (t : E → C) (B : Set E) := {c | Disjoint (fiber t c) B}

structure Covered [Fintype E] [Fintype I] (U : Space I) (R : Space E) (i : E → I)
    (B : Set E) (h : ℕ) : Prop where
  embedding : Injective i
  minor : ∃ W, distance U W ≤ h ∧ HasMinor W R
  inside : ∀ S, Disjoint S B → Compass.Nearby U R i S h

structure Model {M : Type} [Fintype E] [Fintype M] (R L : Space E)
    (d : Link r → ℕ) (j : Steps d → E) (t : E → E) (s : M → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  polarity : Polarity R L
  small : ∀ c, cutOrder L (fiber t c) ≤ 2 ∧ Small (strands j) (allowance 10) (fiber t c)
  clean : QuotientDevice.Clean L t
  shows : QuotientDevice.Shows L t s f
  graphic : Clique.Graphical (L.map f)

def Quotient : Prop :=
  ∀ {E : Type} [Fintype E] (R : Space E) (r : ℕ) (d : Link r → ℕ) (j : Steps d → E),
    height 10 ≤ r → Regular R → Injective j →
    copies R j = paths (ZMod 2) (lo r) (hi r) d →
    ∃ (M : Type) (_ : Fintype M) (L : Space E) (t : E → E) (s : M → E)
      (f : Bits E →ₗ[ZMod 2] Bits M), Model R L d j t s f

def Complement : Prop :=
  ∀ {E : Type} [Fintype E] (r : ℕ) (d : Link r → ℕ) (j : Steps d → E)
    (S : Set E) (b : ℕ), Injective j → Small (strands j) (allowance 10) S →
      allowance 10 + b < (r-1)*(r-1) → b < Sᶜ.ncard

def Sizes : Prop :=
  ∀ {I E M : Type} [Fintype I] [Fintype E] [Fintype M]
    (U : Space I) (R L : Space E) (i : E → I) (B : Set E) (h : ℕ)
    (r : ℕ) (d : Link r → ℕ) (j : Steps d → E)
    (t : E → E) (s : M → E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : ℕ → ℕ),
    Covered U R i B h → Model R L d j t s f → Injective j →
    Monotone g → Minimum.Controlled U g →
    allowance 10 + g (2+2*h) < (r-1)*(r-1) →
      ∀ c ∈ free t B, (fiber t c).ncard ≤ g (2+2*h)

end GroupOptimization.GeneralDeltaIP.Brick

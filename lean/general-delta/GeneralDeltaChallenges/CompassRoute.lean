import GeneralDeltaChallenges.CompassRegion
import GeneralDeltaChallenges.PartialDeviceFringe
import GeneralDeltaChallenges.RationalWallRoute

/-! # A graph condition for the space between two compressions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

open Block Device

abbrev Geometry := ∀ {J V : Type} [Fintype J] [Fintype V],
  (J → V) → (J → V) → V → Set V → ℕ → Prop

def Displayed (Q : Geometry) {E : Type} [Fintype E] (U : Space E) (r : ℕ) :=
  ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (i : J → E) (a b : J → V)
    (o : V) (P : Set V), Injective i ∧ o ∉ P ∧ Q a b o P r ∧ Reads U i a b (insert o P)

def Selected (Q : Geometry) [Fintype M] (G : Space M) (X : Set M) (h r : ℕ) :=
  ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (a b : M → V) (j : J → X)
    (A P D : Set V), G = LinearMap.range (cuts a b) ∧ Region a b X j A P D ∧
    D.ncard ≤ h ∧ Q (point A a j) (point A b j) none (some '' ((Subtype.val : A → V) ⁻¹' P)) r

def Nearby [Fintype E] [Fintype F] (U : Space E) (R : Space F)
    (i : F → E) (S : Set F) (h : ℕ) :=
  ∃ W Z : Space E, Polarity U W ∧ distance W Z ≤ h ∧ Keeps R Z i S

def Found (Q : Geometry) [Fintype E] (U : Space E) (h r : ℕ) :=
  ∃ (F M C : Type) (_ : Fintype F) (_ : Fintype M) (_ : Fintype C)
    (R L : Space F) (i : F → E) (t : F → C) (s : M → C) (f : Bits F →ₗ[ZMod 2] Bits M)
    (X : Set C), Injective i ∧ Nearby U R i (t ⁻¹' X) h ∧ Polarity R L ∧
      QuotientDevice.Clean L t ∧ QuotientDevice.Shows L t s f ∧
      Selected (@Q) (L.map f) (s ⁻¹' X) h r

def Realize : Prop :=
  ∀ Q : Geometry, ∀ {E : Type} [Fintype E] (U : Space E) (h r : ℕ), Found (@Q) U h r →
    ∃ (I : Type) (_ : Fintype I) (T W : Space I), Step U T h ∧
      distance T W ≤ h ∧ Displayed (@Q) W r

def Draw (Q : Geometry) :=
  ∀ d p g, Wall.Settings d p g → ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
    ∀ need : ℕ → ℕ, ∃ H r₁ : ℕ, ∀ r, r₁ ≤ r →
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      Wall.Test d p g L → RationalWall.Given L r a b c →
        ∃ h ≤ H, Found (@Q) (modTwo L) h (need h)

def Begin : Prop :=
  ∀ Q : Geometry, Draw (@Q) → RationalWall.First (@Displayed (@Q))

def Route : Prop :=
  ∀ Q : Geometry, Draw (@Q) → Wall.Finish (@Displayed (@Q)) → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.Compass

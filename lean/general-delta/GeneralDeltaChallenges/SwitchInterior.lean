import GeneralDeltaChallenges.SwitchStar

/-! # A uniform bound on rows individually distinguished by two disjoint sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

def Mobile (a z : E → V) (S : Set V) (h : ℕ) :=
  ∀ {R J : Type} [Fintype R] [Fintype J],
    Fintype.card R + Fintype.card J ≤ h → ∀ (f : R → V) (g : R → J),
      Injective f → Set.range f ⊆ S → Movable a z f g

def restrictions (A : I → Bits V) (X : Set V) (i : I) :=
  restrictCoords (ZMod 2) X (A i)

def Rich (A : I → Bits V) (S : Set V) :=
  ∃ X Y : Set V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
    Injective (restrictions A X) ∧ Injective (restrictions A Y)

def Selection : Prop :=
  ∀ {R : Type} [Fintype R], ∃ n : ℕ, ∀ {I V : Type} [Fintype I]
    (A : I → Bits V) (S : Set V), n ≤ Fintype.card I → Rich A S →
      ∃ (a : R → I) (x y : R × Bool → V), Injective a ∧
        Units (A ∘ a) id x ∧ Units (A ∘ a) id y ∧
        Injective (both x y) ∧ Set.range (both x y) ⊆ S

def DistinctLimit (m h n : ℕ) :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V)
    (A : I → Bits V) (S : Set V), Even A → Mobile a z S h →
    ¬ HasMinor (system a z A) (Clique.gradient m) → Rich A S → Fintype.card I ≤ n

def InteriorBound : Prop := ∀ m, ∃ h n, DistinctLimit m h n

end GroupOptimization.GeneralDeltaIP.Switch

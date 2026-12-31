import GeneralDeltaChallenges.SwitchColumns

/-! # Contracting a graph while retaining arbitrary extra vertex readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def collect [Fintype V] (A : I → Bits V) (q : V → W) (i : I) (w : W) :=
  ∑ v, if q v = w then A i v else 0

structure Model (a z : E → V) (l r : F → W) (q : V → W) : Prop where
  onto : Surjective q
  cells : ∀ w, Tied a z (q ⁻¹' {w})
  simple : Distinct l r
  edges : ∀ e, Bridge a z (q ⁻¹' {l e}) (q ⁻¹' {r e})

def Collect : Prop :=
  ∀ {I V W : Type} [Fintype V] [Fintype W] (A : I → Bits V) (q : V → W),
    (∀ u, applyRows (collect A q) u = applyRows A (u ∘ q)) ∧ (Even A → Even (collect A q))

def Contract : Prop :=
  ∀ {I E F V W : Type} [Fintype V] [Fintype W] (A : I → Bits V)
    (a z : E → V) (l r : F → W) (q : V → W), Model a z l r q →
      HasMinor (system a z A) (system l r (collect A q))

def Fixed (q : V → W) (X : Set V) :=
  ∀ v ∈ X, ∀ u, q u = q v → u = v

def Transfer : Prop :=
  ∀ {I V W : Type} [Fintype V] [Fintype W] (A : I → Bits V)
    (q : V → W) (X : Set V), Fixed q X →
      LinearIndependent (ZMod 2) (restrictions A X) →
        LinearIndependent (ZMod 2) (restrictions (collect A q) (q '' X))

end GroupOptimization.GeneralDeltaIP.Switch

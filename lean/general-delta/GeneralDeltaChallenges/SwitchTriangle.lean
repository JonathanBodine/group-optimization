import GeneralDeltaChallenges.SwitchTemplates

/-! # A bound for independent pairs whose three readings are almost singletons -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

def SparseOn (U : Space V) (x : Bits V) := ∃ a ∈ U, wt (x - a) ≤ 1

def Cover : Prop :=
  ∀ {V : Type} [Fintype V] (U : Space V) (k : ℕ),
    ∃ S : Set V, S.ncard ≤ k * finrank (ZMod 2) U ∧
      ∀ x ∈ U, wt x ≤ k → support x ⊆ S

def ReduceTriangle : Prop :=
  ∀ {V : Type} [Fintype V] (U : Space V),
    ∃ W : Space V, finrank (ZMod 2) W ≤ 4 * finrank (ZMod 2) U ∧
      ∀ x y, SparseOn U x → SparseOn U y → SparseOn U (x+y) →
        x ∈ W ∨ y ∈ W ∨ x+y ∈ W

def Transversal : Prop :=
  ∀ {V J : Type} [Fintype V] [Fintype J] (W : Space V) (x : J × Bool → Bits V),
    LinearIndependent (ZMod 2) x →
    (∀ i, x (i,false) ∈ W ∨ x (i,true) ∈ W ∨ x (i,false) + x (i,true) ∈ W) →
      Fintype.card J ≤ finrank (ZMod 2) W

def TriangleCount : Prop :=
  ∀ {V J : Type} [Fintype V] [Fintype J] (U : Space V) (x : J × Bool → Bits V),
    LinearIndependent (ZMod 2) x →
    (∀ i, SparseOn U (x (i,false)) ∧ SparseOn U (x (i,true)) ∧
      SparseOn U (x (i,false) + x (i,true))) →
        Fintype.card J ≤ 4 * finrank (ZMod 2) U

end GroupOptimization.GeneralDeltaIP.Switch

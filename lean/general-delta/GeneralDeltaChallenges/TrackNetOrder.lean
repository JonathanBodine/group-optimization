import GeneralDeltaChallenges.TrackNetLayers

/-! # A bounded vertex cover at every prefix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def Order : Prop :=
  ∀ {V K : Type} [Fintype V] [Fintype K] {n b : ℕ}
    (G : Set K → V → V → Prop) (p : K → Fin (n+1) → V),
    (∀ u v, ¬G ∅ u v) →
    (∀ (U : Set K) (a : K), a ∉ U → extendsOff (G (insert a U)) (G U) (p a)) →
    (∀ (U : Set K) (a : K), a ∈ U → ∀ i, capacity (G U) (early (p a) i) (late (p a) i) b) →
    ∃ g, layout (G Set.univ) (Fintype.card K * (2*b+1)) g

abbrev Node (K C : Type) (n : ℕ) := (K × Fin (n+1)) ⊕ C

def point (a : K) (i : Fin (n+1)) : Node K C n := .inl (a,i)

def node (L : Plan A K n) : R ⊕ C → Node K C n
  | .inl x => point (L.place x) (L.pos x)
  | .inr c => .inr c

def leg (L : Plan A K n) (U : Set K) (a : K) (i : Fin (n+1)) (c : C) :=
  a ∈ U ∧ contacts L a c ∧ i = L.gap a c

def net (L : Plan A K n) (U : Set K) : Node K C n → Node K C n → Prop
  | .inl (a,i), .inl (b,j) => a ∈ U ∧ a = b ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)
  | .inl (a,i), .inr c => leg L U a i c
  | .inr c, .inl (a,i) => leg L U a i c
  | .inr _, .inr _ => False

def constrained (L : Plan A K n) (b : ℕ) :=
  ∀ (U : Set K) (a : K), a ∈ U → ∀ i,
    capacity (net L U) (early (point a) i) (late (point a) i) b

def Basic : Prop :=
  ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n),
    Injective (node L) ∧ (∀ u v, ¬net L ∅ u v) ∧
    (∀ U u v, net L U u v → net L U v u) ∧
    ∀ (U : Set K) (a : K), a ∉ U → extendsOff (net L (insert a U)) (net L U) (point a)

def NetworkLayout : Prop :=
  ∀ {R C S T K : Type} [Fintype K] [Fintype C] {n b : ℕ} {A : Chart R C S T}
    (L : Plan A K n), constrained L b →
      ∃ g, layout (net L Set.univ) (Fintype.card K * (2*b+1)) g

end GroupOptimization.GeneralDeltaIP.TrackNet

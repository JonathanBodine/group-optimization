import GeneralDeltaChallenges.SwitchContract

/-! # Releasing independent pairs of boundary strip variables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

def foot (J : Type) (l : F → W) (o : W) : F ⊕ StripLabels J → W ⊕ PairIndex J :=
  Sum.elim (Sum.inl ∘ l) (Sum.elim (fun _ ↦ .inl o) (fun j ↦ .inr (j,false)))

def tip (J : Type) (r : F → W) : F ⊕ StripLabels J → W ⊕ PairIndex J :=
  Sum.elim (Sum.inl ∘ r) (Sum.elim Sum.inr (fun j ↦ .inr (j,true)))

def fold (J : Type) (o : W) : W ⊕ PairIndex J → W := Sum.elim id (fun _ ↦ o)

def BorderSpace : Prop :=
  ∀ {F W J : Type} [Fintype W] [Fintype J]
    (A : PairIndex J → Bits (W ⊕ PairIndex J)) (l r : F → W) (o : W),
      system (foot J l o) (tip J r) A =
        strip l r (collect A (fold J o)) (applyRows (fun i ↦ A i ∘ Sum.inr))

def scheme (a z : E → V) (l r : F → W) (o : W) (q : V → W)
    (x : PairIndex J → V) (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) :=
  (∀ b, Model a z (foot J l o) (tip J r) (u b)) ∧
  (∀ b, fold J o ∘ u b = q) ∧
  (∀ b v, v ∉ Set.range x → u b v = u 0 v) ∧
  ∀ b i, u b (x i) = if b i = 0 then Sum.inl o else Sum.inr i

def stripMap [Fintype V] [Fintype J] (A : PairIndex J → Bits V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) (b : Bits (PairIndex J)) :=
  applyRows (fun i ↦ collect A (u b) i ∘ Sum.inr)

def Changes : Prop :=
  ∀ {E F V W J : Type} [Fintype V] [Fintype J] (a z : E → V) (l r : F → W)
    (o : W) (q : V → W) (x : PairIndex J → V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J), Injective x → scheme a z l r o q x u →
      ∀ (A : PairIndex J → Bits V) b i j,
        stripMap A u b (Pi.single j 1) i =
          stripMap A u 0 (Pi.single j 1) i + b j * A i (x j)

def AllStrips : Prop :=
  ∀ {E F V W J : Type} [Fintype V] [Fintype J] [Fintype W] (a z : E → V) (l r : F → W)
    (o : W) (q : V → W) (x : PairIndex J → V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J), scheme a z l r o q x u →
      ∀ (A : PairIndex J → Bits V) b,
        HasMinor (system a z A) (strip l r (collect A q) (stripMap A u b))

end GroupOptimization.GeneralDeltaIP.Switch

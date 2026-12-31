import GeneralDeltaChallenges.TrackQuotient

/-! # Connecting strip pairs along the exterior of a graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

variable {F : Type} {S : Set V} {c : V → Option (PairIndex J)}

def zone (S : Set V) (c : V → Option (PairIndex J)) (i : Option (PairIndex J)) :=
  {v ∈ S | c v = i}

structure Paint (a z : E → V) (S : Set V) (c : V → Option (PairIndex J)) : Prop where
  used : ∀ i, (zone S c i).Nonempty
  tied : ∀ i, Tied a z (zone S c i)
  attach : ∀ i, Bridge a z (zone S c none) (zone S c (some i))
  pairs : ∀ i, Bridge a z (zone S c (some (i,false))) (zone S c (some (i,true)))
  outside : ∀ e, a e ∈ S → z e ∉ S → c (a e) = none
  back : ∀ e, z e ∈ S → a e ∉ S → c (z e) = none

def Painted (a z : E → V) (S : Set V) (x : PairIndex J → V) :=
  Set.range x ⊆ S ∧ ∃ c : (PairIndex J → Bool) → V → Option (PairIndex J),
    (∀ b, Paint a z S (c b)) ∧
    (∀ b v, v ∉ Set.range x → c b v = c (fun _ ↦ false) v) ∧
    ∀ b i, c b (x i) = if b i then some i else none

def color (S : Set V) (q : V → W) (c : V → Option (PairIndex J)) (v : V) : W ⊕ PairIndex J :=
  if v ∈ S then (c v).elim (.inl (q v)) Sum.inr else .inl (q v)

def StripGraph : Prop :=
  ∀ {E F V W J : Type} (a z : E → V) (l r : F → W) (o : W) (S : Set V) (q : V → W)
    (c : V → Option (PairIndex J)), Shrink q S o → QuotientGraph a z q l r →
    Paint a z S c → Model a z (foot J l o) (tip J r) (color S q c)

def PaintedBorder : Prop :=
  ∀ {E V J : Type} [Fintype E] [Fintype V] (a z : E → V) (X S : Set V)
    (x : PairIndex J → V) (h : ℕ), Disjoint X S → Guard a z X S h →
    Painted a z S x → Border a z X x h

end GroupOptimization.GeneralDeltaIP.Tracks

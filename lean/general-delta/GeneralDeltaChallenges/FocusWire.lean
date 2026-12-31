import GeneralDeltaChallenges.FocusChecks

/-! # The consistency test for a cographic center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}
    {B : Type} {g : (C → Bits M) →ₗ[ZMod 2] Bits B}

def owner (H : Set V) (i : M) (v w : V) : V ⊕ M :=
  if v ∈ H then Sum.inl v else if w ∈ H then Sum.inl w else Sum.inr i

def first (G : Mark.Ends M V) (H : Set V) (i : M) :=
  owner H i (G.tail i) (G.head i)

def last (G : Mark.Ends M V) (H : Set V) (i : M) :=
  owner H i (G.head i) (G.tail i)

def packet (G : Mark.Ends M V) (H : Set V) (c : V ⊕ M) : Set M :=
  {i | first G H i = c ∨ last G H i = c}

/-- Every selected vertex is the center of a three-edge star. -/
def Stars (G : Mark.Ends M V) (H : Set V) :=
  ∀ v ∈ H, ∃ e a, Injective e ∧ Mark.IsStar G e v a

def Regroup : Prop :=
  ∀ {M V C : Type} [Fintype M] [Fintype V] [Fintype C] (G : Mark.Ends M V)
    (q : C → Set M), (∀ i, ∃ c, i ∈ q c) →
    (∀ c, Device.Shape (dual (Mark.tension G)) (q c)) →
    11 ≤ Fintype.card M → InternalFour (dual (Mark.tension G)) →
    ∃ (H : Set V) (d : C → V ⊕ M), Stars G H ∧
      (∀ j, seen q (fiber d j) = packet G H j) ∧ ∀ j, (packet G H j).ncard ≤ 3

def values (a : M → C) : (C → Bits M) →ₗ[ZMod 2] Bits M where
  toFun x i := x (a i) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For unselected vertices check the ordinary graph balance.
On an edge with two selected ends check that they give the same bit.
On all other edges the two owners already coincide. -/
def test [Fintype M] (G : Mark.Ends M V) (H : Set V) :
    ((V ⊕ M) → Bits M) →ₗ[ZMod 2] Bits (V ⊕ M) :=
  LinearMap.pi fun c ↦ Sum.elim
    (fun v ↦ if v ∈ H then 0 else
      (dotProductBilin (ZMod 2) (ZMod 2) (G.diff (Pi.single v 1))).comp (values (first G H)))
    (fun i ↦ (LinearMap.proj i).comp (values (first G H) - values (last G H))) c

def WireTest : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (H : Set V),
    Use (packet G H) (test G H) ∧ Accept (dual (Mark.tension G)) (packet G H) (test G H)

def WireContacts : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (H : Set V), Stars G H →
    Contact (dual (Mark.tension G)) (test G H)

end GroupOptimization.GeneralDeltaIP.Focus

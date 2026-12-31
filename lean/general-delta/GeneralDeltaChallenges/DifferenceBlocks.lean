import GeneralDeltaChallenges.MixedDifference
import GeneralDeltaChallenges.ScaleHit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Individually removable blocks in a set lattice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

structure Tile (V I : Type) where
  common : Finset V
  slots : I → Finset V

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]

def Tile.cut (t : Tile V I) (A : Finset I) : Finset V :=
  t.common ∪ A.biUnion t.slots

def Tile.whole (t : Tile V I) : Finset V := t.cut univ

structure Tile.Good (t : Tile V I) (B : Finset V) (f : Finset V → K) : Prop where
  sub : t.whole ⊆ B
  apart : Apart univ t.slots
  free : ∀ i, Disjoint t.common (t.slots i)
  active : top f t.slots ≠ 0

/-- The cut of the empty selection removes the common part only. -/
def Tile.Offers (t : Tile V I) (L : Finset (Finset V)) (F : Finset V → ℚ)
    (B : Finset V) (z : ℚ) : Prop :=
  ∀ A, B \ t.cut A ∈ L ∧ z ≤ F (B \ t.cut A)

/-- Simultaneous deletion estimates will follow from the individual estimates. -/
structure Stock (L : Finset (Finset V)) (F : Finset V → ℚ)
    (f : Finset V → K) (g : Finset V → G) (B : Finset V) (t : J → Tile V I) (z : ℚ) : Prop where
  mem : B ∈ L
  primary : f B = f ∅
  second : g B = g ∅
  value : z ≤ F B
  split : ∀ i j, i ≠ j → Disjoint (t i).whole (t j).whole
  good : ∀ i, (t i).Good B f
  offers : ∀ i, (t i).Offers L F B z

def Tile.trim (t : Tile V I) (S : Finset V) : Tile V I :=
  ⟨t.common \ S, fun i => t.slots i \ S⟩

/-- Fixing the bits of B permits removing those bits from a new active block. -/
def TileTransfer : Prop :=
  ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
    {B S : Finset V} {f : Finset V → K} {t : Tile V I},
    Degree (Fintype.card I) f → t.Good S (fun X => f (B ∪ X)) →
    (t.trim B).Good (B ∪ S) f

end GroupOptimization.GeneralDeltaIP.PolyHit

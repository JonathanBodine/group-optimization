import GeneralDeltaChallenges.WallRegionMask
import GeneralDeltaChallenges.WallRegionBelt

/-! # Subwalls and the sets of labels that see them -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.touches (P : Panel a m t) (X : Set (Site P.r)) :=
  {e | (P.loc e ∩ X).Nonempty}

def Panel.withinSet (P : Panel a m t) (X : Set (Site P.r)) :=
  {e | P.loc e ⊆ X}

structure Window (P : Panel a m t) where
  h : ℕ
  x : ℕ
  y : ℕ
  p : Site h → Site P.r
  l : Link h → Link P.r
  high : 2 ≤ h
  placed : Placed x y p l
  sub : Set.range p ⊆ Set.range P.p
  keep : ∀ i : Steps (P.D ∘ l), Sum.inr (step P.D l i) ∈ P.labels

def Window.edges (W : Window P) : Steps (P.D ∘ W.l) → P.Labels :=
  fun i ↦ ⟨Sum.inr (step P.D W.l i),W.keep i⟩

def Window.streets (W : Window P) := Set.range W.edges
def Window.nodes (W : Window P) := Set.range (node P.D W.p W.l)
def Window.tiles (W : Window P) := Set.range W.p

def Panel.all (P : Panel a m t) : Window P where
  h := 12*t
  x := P.x
  y := P.y
  p := P.p
  l := P.l
  high := by have := P.high; omega
  placed := P.shift
  sub := Set.Subset.rfl
  keep i := (P.steps i).property

def Drawn : Prop :=
  ∀ a m t (P : Panel a m t) (W : Window P), Injective W.edges ∧
    copies P.R W.edges = paths (ZMod 2) (lo W.h) (hi W.h) (P.D ∘ W.l) ∧
    W.streets.Nonempty ∧ W.streets ⊆ P.withinSet W.tiles ∧
    ∀ e : P.Labels, (∃ i, e.val = Sum.inr i) → P.loc e ⊆ W.tiles → e ∈ W.streets

def Equalized : Prop :=
  ∀ a m t (P : Panel a m t) (W : Window P) (x : Bits (P.F ⊕ Mark P.D)),
    (∀ e ∈ W.streets, P.output x e = 0) →
      ∃ b, ∀ v ∈ W.nodes, x (.inr v) = b

def Frame : Prop :=
  ∀ a m t (P : Panel a m t) (c : Site P.r) (k : ℕ), 2 ≤ k → P.deep c (10*k) →
    ∃ W : Window P, k ≤ W.h ∧
      (∀ v, far k c v → v ∈ W.tiles) ∧ (∀ v ∈ W.tiles, far (10*k) c v) ∧
      (∀ v, far k c (P.own v) → v ∈ W.nodes)

end GroupOptimization.GeneralDeltaIP.WallRegion

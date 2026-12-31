import GeneralDeltaChallenges.WallRegionMode

/-! # A reusable regular rectangle for the geometric argument -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

structure Panel (a m t : ℕ) where
  F : Type
  [finite : Fintype F]
  r : ℕ
  x : ℕ
  y : ℕ
  D : Link r → ℕ
  T : Relations.Rel F (Mark D)
  q : F → F
  o : Site r
  p : Site (12*t) → Site r
  l : Link (12*t) → Link r
  high : a+20 ≤ t
  shift : Placed x y p l
  remote : o ∉ Set.range p
  outside : o ∉ middleBox r x y t
  faithful : Faithful T
  even : EvenMarks T
  parts : Supports T q
  connected : Connected T q
  patch : Patch D T q (middleBox r x y t) o a
  mode : Mode (middleBox r x y t) (oddSites D T q o) m
  regular : Regular (rectangle D T q x y t l)

attribute [instance] Panel.finite

variable {a b m t : ℕ}

abbrev Panel.Labels (P : Panel a m t) := ↥(strip P.D P.T P.q P.x P.y t P.l)
def Panel.R (P : Panel a m t) : Space P.Labels := rectangle P.D P.T P.q P.x P.y t P.l
def Panel.B (P : Panel a m t) : Set P.Labels := edgeFringe P.D P.T P.q P.x P.y t P.l
def Panel.lengths (P : Panel a m t) := P.D ∘ P.l
def Panel.steps (P : Panel a m t) : Steps P.lengths → P.Labels :=
  label P.D P.T P.q P.x P.y t P.l

def Exact : Prop :=
  ∀ a m t (P : Panel a m t), Injective P.steps ∧
    copies P.R P.steps = paths (ZMod 2) (lo (12*t)) (hi (12*t)) P.lengths

def Build : Prop :=
  ∀ {I : Type} [Fintype I] (L : Submodule ℚ (I → ℚ)) (r a b c : ℕ) (s : ℕ → ℕ),
    1 ≤ c → (∀ m, a+20 ≤ s m) → c * required s ≤ r →
    RationalWall.Given L r a b c →
    ∃ m ≤ Level s, ∃ (P : Panel a m (s m)) (i : P.Labels → I), Brick.Covered (modTwo L) P.R i P.B (b+1)

end GroupOptimization.GeneralDeltaIP.WallRegion

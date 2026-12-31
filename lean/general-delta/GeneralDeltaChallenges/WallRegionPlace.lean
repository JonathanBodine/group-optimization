import GeneralDeltaChallenges.FringeRim
import GeneralDeltaChallenges.BrickHeight
import GeneralDeltaChallenges.RationalWallLocal

/-! # Translated subwalls with all steps of each path retained -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

structure Placed (x y : ℕ) (p : Site s → Site r) (l : Link s → Link r) : Prop where
  parity : (x+y)%2 = 0
  sites : Injective p
  links : Injective l
  column : ∀ u, col (p u) = x + col u
  level : ∀ u, row (p u) = y + row u
  left : ∀ i, lo r (l i) = p (lo s i)
  right : ∀ i, hi r (l i) = p (hi s i)

def Place : Prop :=
  ∀ r s x y : ℕ, 1 ≤ x → 1 ≤ y → x+2*s < 2*r → y+s < r → (x+y)%2 = 0 →
    ∃ (p : Site s → Site r) (l : Link s → Link r), Placed x y p l

def step (D : Link r → ℕ) (l : Link s → Link r) : Steps (D ∘ l) → Steps D :=
  fun i ↦ ⟨l i.1,i.2⟩

def node (D : Link r → ℕ) (p : Site s → Site r) (l : Link s → Link r) :
    Mark (D ∘ l) → Mark D :=
  Sum.map p (fun i ↦ ⟨l i.1,i.2⟩)

def Restrict : Prop :=
  ∀ r s x y (D : Link r → ℕ) (p : Site s → Site r) (l : Link s → Link r),
    Placed x y p l →
      Injective (step D l) ∧ Injective (node D p l) ∧
      (∀ i, source (lo r) D (step D l i) = node D p l (source (lo s) (D ∘ l) i)) ∧
      (∀ i, target (hi r) D (step D l i) = node D p l (target (hi s) (D ∘ l) i)) ∧
      copies (paths (ZMod 2) (lo r) (hi r) D) (step D l) =
        paths (ZMod 2) (lo s) (hi s) (D ∘ l)

def Fill : Prop :=
  ∀ r s x y (p : Site s → Site r) (l : Link s → Link r), Placed x y p l →
    (∀ P : Site r, x+2 ≤ col P → col P < x+2*s → y+2 ≤ row P → row P < y+s →
      P ∈ Set.range p) ∧
    (∀ e : Link r, lo r e ∈ Set.range p → hi r e ∈ Set.range p → e ∈ Set.range l)

end GroupOptimization.GeneralDeltaIP.WallRegion

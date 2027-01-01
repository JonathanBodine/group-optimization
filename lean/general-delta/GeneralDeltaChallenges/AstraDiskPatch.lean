import GeneralDeltaChallenges.ExchangeWindow
import GeneralDeltaChallenges.RationalWallInput

/-! # A path of arbitrary length and a proportional regular patch (8.6) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

/-- Coordinates of a wall vertex lying at least ceil(t/4) from each side. -/
def inner (r x y t : ℕ) := {P : Site r | 4*x+t ≤ 4*col P ∧ 4*col P + 4 + t ≤ 4*(x+t) ∧
    4*y+t ≤ 4*row P ∧ 4*row P + 4 + t ≤ 4*(y+t)}

def TrialBound (d p b h : ℕ) :=
  ∀ {F : Type} [Fintype F] (r : ℕ) (D : Link r → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ))
    (T : Relations.Rel F (Tracks.Mark D)), RationalWall.Input d p D L → Faithful T → EvenMarks T →
    distance (modTwo L) (wallSpace D T) ≤ b →
    ∀ x y t, x+t ≤ 2*r+1 → y+t ≤ r+1 →
    ∀ j : Link r, lo r j ∉ square r x y t → hi r j ∉ square r x y t →
    ∀ A : Set (Tracks.Mark D), Set.InjOn (owner D) A → A ⊆ owner D ⁻¹' inner r x y t →
    PathExchange.trial T A (internalMarks D j) → A.ncard ≤ h

/-- Charts with the same physical part and unchanged vertex entries
off the indicated sites. Their rank difference is the rank of the
change of the reading map on the physical coefficient space. -/
def Change (T T' : Relations.Rel F V) (Y : Set V) (k : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → F) (f g : Chart I (F ⊕ V)),
    Identity (Sum.inl ∘ p) f ∧ Identity (Sum.inl ∘ p) g ∧
    LinearMap.range f = T ∧ LinearMap.range g = T' ∧ loss f g ≤ k ∧
    ∀ x e, e ∉ Sum.inr '' Y → g x e = f x e

def Local (D : Link r → ℕ) (T : Relations.Rel F (Tracks.Mark D)) (q : F → H)
    (B : Set (Site r)) (a : ℕ) :=
  Supports T q ∧ ∀ j, (∃ P ∈ window r, P ∉ B ∧ Active D T q j P) →
    ∀ P Q, P ∉ B → Q ∉ B → Active D T q j P → Active D T q j Q → far a P Q

def RegularSquare (d p b a : ℕ) :=
  ∃ B₁ r₁ c : ℕ, 1 ≤ c ∧
  ∀ {F H : Type} [Fintype F] [Fintype H] (r : ℕ), r₁ ≤ r →
    ∀ (D : Link r → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ))
      (T : Relations.Rel F (Tracks.Mark D)), RationalWall.Input d p D L → Faithful T → EvenMarks T →
    distance (modTwo L) (wallSpace D T) ≤ b →
    ∀ q : F → H, ∀ B : Set (Site r), B.ncard ≤ a → Local D T q B a →
    ∃ (T' : Relations.Rel F (Tracks.Mark D)) (z : F → H × Bool) (o : Site r) (x y n : ℕ),
      Faithful T' ∧ EvenMarks T' ∧ Supports T' z ∧ (∀ e, (z e).1 = q e) ∧
      remote o ∧ Change T T' (insert (.inl o) (owner D ⁻¹' B)) B₁ ∧
      distance (modTwo L) (wallSpace D T') ≤ B₁ ∧
      1 ≤ n ∧ r ≤ c * n ∧ room r x y n ∧ square r x y n ⊆ window r ∧
      Disjoint (square r x y n) B ∧ PortCut.Patch D T' z (square r x y n) o a ∧
      Patchwork.Both (wallSpace D T') (Patchwork.region D T' z (square r x y n))

end Patch

def BoundedPatch : Prop :=
  ∀ d p b : ℕ, 2 ≤ d → 5 ≤ p →
    (∃ h, Patch.TrialBound d p b h) ∧ ∀ a : ℕ, 1 ≤ a → Patch.RegularSquare d p b a

end GroupOptimization.GeneralDeltaIP.Astra.Disk

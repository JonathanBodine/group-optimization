import GeneralDeltaChallenges.WallRegionParts

/-! # A choice of scale for parts using the exceptional vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

def Mode (X A : Set (Site r)) (m : ℕ) :=
  if m = 0 then Disjoint X A else
    ∀ i j, room r i j m → square r i j m ⊆ X → (square r i j m ∩ A).Nonempty

def Level (s : ℕ → ℕ) := 24 * s 0 + 2

def required (s : ℕ → ℕ) := max (Level s) (24 * s (Level s) + 2)

def Choose : Prop :=
  ∀ r a b n (s : ℕ → ℕ) (A : Set (Site r)),
    room r a b n → required s ≤ n →
    ∃ m ≤ Level s, ∃ (x y : ℕ) (p : Site (12*s m) → Site r) (l : Link (12*s m) → Link r),
      Fit r x y (s m) (square r a b n) p l ∧ Mode (middleBox r x y (s m)) A m

def oddSites (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r) :=
  {P | ∃ j, Active D T q j P ∧ meets T q j (.inl o)}

end GroupOptimization.GeneralDeltaIP.WallRegion

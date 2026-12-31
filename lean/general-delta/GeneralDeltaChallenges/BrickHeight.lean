import GeneralDeltaChallenges.BrickWall

/-! # An explicit wall height for the small-shore orientation and width bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

def height (w : ℕ) := 20*w + 2
def allowance (w : ℕ) := limit w 4 6

def WallTangle : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (r w : ℕ) (d : Link r → ℕ) (f : Steps d → E),
    1 ≤ w → height w ≤ r → Injective f → copies U f = paths (ZMod 2) (lo r) (hi r) d →
    Flag.Tangle U w (Small (strands f) (allowance w)) ∧ w < branchWidth U

def InteriorWidth : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (r w : ℕ), 1 ≤ w → height w ≤ r →
    WallOn U r ∨ WallOn (dual U) r → w < branchWidth U

def Outside : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (r w n : ℕ) (S : Set E),
    1 ≤ w → height (w+n) ≤ r → S.ncard ≤ n →
    WallOn U r ∨ WallOn (dual U) r → w < branchWidth (project U Sᶜ)

end GroupOptimization.GeneralDeltaIP.Brick

import GeneralDeltaChallenges.WallRegionPanel

/-! # Grounding every site outside paths met by a shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {r : ℕ} {D : Link r → ℕ}

def roots (D : Link r → ℕ) (A : Set (Link r)) (o : Site r) : Set (Mark D) :=
  Sum.inl '' (insert o (lo r '' A ∪ hi r '' A))

def exceptions (A : Set (Link r)) := lo r '' A

def Vanish : Prop :=
  ∀ r, 2 ≤ r → ∀ (D : Link r → ℕ) (A : Set (Link r)) (o : Site r)
    (u : Bits (Mark D)), (∀ v ∈ roots D A o, u v = 0) →
    (∀ e : Steps D, e.1 ∉ A → diff (ZMod 2) (source (lo r) D) (target (hi r) D) u e = 0) →
      ∀ v, owner D v ∉ exceptions A → u v = 0

def Roots : Prop :=
  ∀ r (D : Link r → ℕ) (A : Set (Link r)) (o : Site r),
    (roots D A o).ncard ≤ 2*A.ncard+1 ∧ (exceptions A).ncard ≤ A.ncard

end GroupOptimization.GeneralDeltaIP.WallRegion

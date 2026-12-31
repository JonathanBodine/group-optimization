import GeneralDeltaChallenges.WallRegionMask

/-! # Physical labels follow their active potentials in a direct split -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Opposite : Prop :=
  ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (q : F → F)
    (S : Set F) (e : F) (v o : V), Faithful T → EvenMarks T → Supports T q →
    Connected T q → e ∈ S → v ≠ o → meets T q (q e) v →
    ∃ x ∈ dual T, (∀ i, ¬ meets T q (q i) v → x (.inl i) = 0) ∧
    ∀ y ∈ dual T, ∀ b : ZMod 2,
      (∀ i, q i = q e → y (.inl i) = S.indicator (phys F V x) i) →
      (∀ w, w ≠ o → meets T q (q e) w → y (.inr w) = b) →
      (meets T q (q e) o → b = y (.inr o)) → False

end GroupOptimization.GeneralDeltaIP.WallRegion

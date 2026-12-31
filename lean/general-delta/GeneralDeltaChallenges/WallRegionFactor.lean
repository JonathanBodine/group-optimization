import GeneralDeltaChallenges.WallRegionPanel

/-! # A test on a physical factor meeting a shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Local (q : F → F) (h : F) (z : Bits (F ⊕ V)) :=
  ∀ e, q e ≠ h → z (.inl e) = 0

def Factor : Prop :=
  ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (q : F → F)
    (S : Set F) (e : F) (v : V), Faithful T → Supports T q → Connected T q →
    e ∈ S → meets T q (q e) v →
      ∃ z ∈ T, Local q (q e) z ∧ ∃ x ∈ dual T, (∀ w, w ≠ v → x (.inr w) = 0) ∧
        phys F V z ⬝ᵥ S.indicator (phys F V x) = 1

def Isolate : Prop :=
  ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (q : F → F)
    (h : F) (v : V) (x : Bits (F ⊕ V)), Faithful T → Supports T q →
    x ∈ dual T → (∀ w, w ≠ v → x (.inr w) = 0) →
      ∃ y ∈ dual T, (∀ i, q i = h → y (.inl i) = x (.inl i)) ∧
        ∀ i, q i ≠ h → ¬ meets T q (q i) v → y (.inl i) = 0

end GroupOptimization.GeneralDeltaIP.WallRegion

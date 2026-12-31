import GeneralDeltaChallenges.WallRegionBand
import GeneralDeltaChallenges.WallRegionReflect

/-! # Independence and connectivity of disk and band supports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

def Panel.peripheral (P : Panel a m t) (z : P.Labels → P.Labels) (s : M → P.Labels) :=
  (s ⁻¹' Brick.free z P.B)ᶜ

def Panel.broad (P : Panel a m t) (z : P.Labels → P.Labels) (s : M → P.Labels)
    (L : Space P.Labels) (V : Space M) [Fintype M] (b : ℕ) :=
  ∀ X ⊆ Brick.free z P.B,
    branchWidth (project L (z ⁻¹' X)) ≤ b + 3 * branchWidth (project V (s ⁻¹' X))

def Panel.encloses (P : Panel a m t) (z : P.Labels → P.Labels) (X : Set P.Labels)
    (A B : Set (Site P.r)) :=
  P.blocks z A ⊆ X ∧ X ⊆ P.blocks z B

def base (a m b w : ℕ) :=
  80*(start a m + Brick.height (b + 3*w + 1) + reach a m)

def MarkedDisk : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
    (c : Site P.r) (b w d : ℕ),
    Brick.Model P.R L P.lengths P.steps z s f → P.central c → P.broad z s L (L.map f) b →
    base a m b w ≤ d → 81*d ≤ t →
    ∃ X, P.encloses z X (ball c d) (ball c (80*d)) ∧
      X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ball c (81*d) ∧
      Together (L.map f) (s ⁻¹' X) (s ⁻¹' X) ∧ w < branchWidth (project (L.map f) (s ⁻¹' X))

def MarkedBand : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
    (c : Site P.r) (u : ℕ),
    Brick.Model P.R L P.lengths P.steps z s f → P.central c →
    80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
    ∃ X, P.encloses z X (ring c (2*u) (96*u)) (ring c u (128*u)) ∧
      X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ring c (u/2) (129*u) ∧
      Together (L.map f) (s ⁻¹' X) (s ⁻¹' X)

end GroupOptimization.GeneralDeltaIP.WallRegion

import GeneralDeltaChallenges.WallRegionPanel
import GeneralDeltaChallenges.BrickSupply

/-! # The remaining geometric selection on an explicit graph with a protected interior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

open Brick DeviceClique Compass

def Pick (Q : Geometry) {a m t : ℕ} (P : Panel a m t) (u n h w : ℕ) :=
  ∀ {M : Type} [Fintype M] (L : Space P.Labels) (z : P.Labels → P.Labels)
    (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Model P.R L P.lengths P.steps z s f → Lacks n (L.map f) →
    (∀ c ∈ free z P.B, (Block.fiber z c).ncard ≤ u) →
    (∀ X ⊆ free z P.B, branchWidth (project L (z ⁻¹' X)) ≤
        u + 3 * branchWidth (project (L.map f) (s ⁻¹' X))) →
    ∃ X ⊆ free z P.B, Selected (@Q) (L.map f) (s ⁻¹' X) h w

def Search (Q : Geometry) :=
  ∀ a m u n : ℕ, ∃ h : ℕ, ∀ w, ∃ t₀, ∀ t, t₀ ≤ t → ∀ P : Panel a m t, Pick (@Q) P u n h w

def First : Prop := ∀ Q : Geometry, Search (@Q) → Draw (@Q)

def Route : Prop :=
  ∀ Q : Geometry, Search (@Q) → Wall.Finish (@Displayed (@Q)) → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.WallRegion

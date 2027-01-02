module

public import Challenges.DeltaModularIP.Shared.Drawings

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.PlaneWall

/-- Lemma D.10(4). The outgoing unit direction of an edge end. -/
def endRay (P : PolygonalPath) (b : Bool) : ℂ :=
  let d := if b then P.w (P.n-1) - P.w P.n else P.w 1 - P.w 0
  d / ‖d‖

/-- Step 5. The scale ρ₀. -/
def scale (α : ℕ) : ℝ := 100 * α

end GroupOptimization.DeltaModularIP.PlaneWall

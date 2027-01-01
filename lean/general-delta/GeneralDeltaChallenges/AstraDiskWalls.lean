import GeneralDeltaChallenges.Paper3WallPacking
import GeneralDeltaChallenges.BrickHeight

/-! # 8.8 and D.15. Branch-width of graphs and mixed brick bounds -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations WallGraph Paper.S3
open scoped Classical

def WallsOrBounded : Prop :=
  VertexWall ∧
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V),
    let U := LinearMap.range (Clique.cuts a b)
    (∀ w, VertexLayout a b w Set.univ → branchWidth U ≤ w) ∧
    (Fintype.card E ≤ 1 → branchWidth U = 0)

open Wall Subdivision Brick Replication

def Shore {E : Type} {r : ℕ} (b : Tile r → Set E)
    (p : Link r → Set E) (Y : Set E) (k : ℕ) :=
  (hit b Y).ncard ≤ (13*k)^2 ∧ (hit p Y).ncard ≤ 6*(13*k)^2

def MixedBricks : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (U : Space E) (d : Link r → ℕ) (f : Steps d → E)
    (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
    2 ≤ r → Function.Injective f → copies U f = paths (ZMod 2) (lo r) (hi r) d →
    Placed v → Drawn v e →
    let b := expanded f (fun j ↦ Set.range (e j))
    ((r-1) ≤ 32 * branchWidth U ∧ (r-1) ≤ 32 * branchWidth (dual U)) ∧
      ∀ Y k, cutOrder U Y ≤ k → (mixed b Y).ncard ≤ 4*k ∧
      (13*k+1 < r →
        (Shore b (strands f) Y k ∨ Shore b (strands f) Yᶜ k) ∧
        (2*(13*k)^2 < (r-1)^2 →
          ¬ (Shore b (strands f) Y k ∧ Shore b (strands f) Yᶜ k)))

end GroupOptimization.GeneralDeltaIP.Astra.Disk

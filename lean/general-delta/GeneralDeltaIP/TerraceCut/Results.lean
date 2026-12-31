import GeneralDeltaIP.TerraceEarly.Results
import GeneralDeltaIP.TerraceOff.Results
import GeneralDeltaIP.TerraceLink.Results
import GeneralDeltaIP.TerraceMargin.Results

/-! # A linked separator supplies a fan frontier -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

theorem earlyBarrier : Terrace.Exact := exactOf wallOff

theorem atCut : AtCut := by
  intro E V M _ _ n G S p A B P H U f o t R w net margin size bound
  have high : ∀ y ∈ Set.range t, 3*n ≤ f y := by
    rintro _ ⟨i,rfl⟩
    exact net.grid.deep _ _ (net.grid.tops i)
  obtain ⟨D,K,bar,low,_,tails⟩ :=
    earlyBarrier G.a G.b H U f _ n w net.route net.rows high net.traffic size bound
  obtain ⟨Z,front⟩ := split G S p A B P H U f o D K _ margin net.ordinary bar low
  exact ⟨Option K,inferInstance,D,contacts o K,Z,front,
    .inr (link G H U f o t R D K net bar.apart low tails)⟩

end GroupOptimization.GeneralDeltaIP.Terrace

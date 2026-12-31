import GeneralDeltaIP.WallGraphBypass.Core
import GeneralDeltaIP.WallGraphSelect.Results
import GeneralDeltaIP.WallGraphAvoid.Results
import GeneralDeltaIP.WallGraphMiss.Results
import GeneralDeltaIP.WallRegionBands.Results
import GeneralDeltaIP.WallRegionRoute.Results

/-! # Reducing compass selection to two regions in the marked graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

theorem avoid : Avoid := avoid_of_crossing crossing

theorem bypass : Bypass := bypass_of_miss miss avoid

theorem choose : Choose := by
  intro Q flat a m b p
  obtain ⟨h,assign⟩ := flat p
  refine ⟨h,?_⟩
  intro r
  obtain ⟨w,candidates⟩ := assign r
  obtain ⟨t₀,arrange⟩ := surround a m b (h*h+1) w
  refine ⟨t₀,?_⟩
  intro t high P M _ L z s f model lack _ width
  obtain ⟨G,gi,u,v,eq⟩ := model.graphic
  change L.map f = graph u v at eq
  refine ⟨Brick.free z P.B,Set.Subset.rfl,?_⟩
  have witness := arrange t high P L z s f model width
  rw [eq] at witness lack ⊢
  obtain ⟨R⟩ := witness
  obtain ⟨D,A,W,small,dis,config⟩ := candidates u v R.disk R.live lack R.wide
  obtain ⟨i,clear⟩ := bypass u v _ _ _ R D A W
    (Nat.lt_succ_of_le (Nat.mul_le_mul small small)) (fun i ↦ (config i).1) dis
  exact select (@Q) u v _ _ _ _ _ h r (config i).1 (config i).2 small clear

theorem route : Route := fun Q flat ↦ WallRegion.route (@Q) (choose (@Q) flat)

end GroupOptimization.GeneralDeltaIP.WallGraph

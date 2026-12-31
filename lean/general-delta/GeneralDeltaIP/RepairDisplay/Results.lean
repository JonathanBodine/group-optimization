import GeneralDeltaIP.RepairUniform.Results
import GeneralDeltaIP.RepairDescend.Results
import GeneralDeltaIP.RepairVertical.Results
import GeneralDeltaIP.RepairCorrection.Results

/-! # Repairing a display while controlling its domain, kernel and map -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

theorem extract : Extract := by
  rintro E M _ _ U f k ⟨R,even,gen,near⟩
  obtain ⟨faithful,dom,ker,_⟩ := displaySpec U f
  obtain ⟨Q,sub,inj,pairs,proj,vanish,spent⟩ :=
    clearVertical (display U f) R k faithful near gen
  obtain ⟨g,eq,rank⟩ := mapCorrection U f R Q k near sub inj
  have read (x) (hx : x ∈ Q) : g (phys E M x) = marks E M x :=
    (((displaySpec (domain Q) g).2.2.2 x).mp (eq ▸ hx)).2.symm
  have map := pairMap Q (LinearMap.id) g pairs (fun _ h ↦ even _ (sub h))
    (fun _ ↦ le_rfl) (fun _ ↦ rfl) read
  refine ⟨domain Q,g,map,?_,?_,?_,rank⟩
  · rw [← eq,two_mul]
    exact (distance_triangle _ R _).trans (Nat.add_le_add near spent)
  · have bound := (distance_map_le _ _ (phys E M)).trans near
    rw [proj,← dom]
    exact bound
  have bound := (distance_map_le _ _ (phys E M)).trans
    ((distance_inf_le _ _ (LinearMap.ker (marks E M))).trans near)
  have kg := (displaySpec (domain Q) g).2.2.1
  rw [← eq,vanish] at kg
  rw [← kg,← ker]
  exact bound

theorem displayBound : DisplayBound := by
  intro E M _ _ U f k even tables
  exact extract U f _ (tableRepair _ _ (displaySpec U f).1 even tables)

end GroupOptimization.GeneralDeltaIP.PairRepair

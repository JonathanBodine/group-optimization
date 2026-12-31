import GeneralDeltaIP.FlowTariff.Extract

/-! # Solving arbitrary signed binary transshipments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

open Tariff Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem step : Step := by
  intro Ω src n m f c hs hg hc
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have graph := bitData_iff.mp hg
  have w := bitData_iff.mp hc
  have tilted := Binary.map seed w fun _ a ↦ Box.tiltCode a.len a
  obtain ⟨Z,h,z⟩ := Tariff.solve true seed graph tilted (fun i ↦ trial_ok _ _)
  have use := Binary.map seed (w.pair z.snd.snd) fun _ a ↦ usageCode a.fst.len a.snd
  have r := Binary.map seed z.fst.snd fun _ a ↦ rateCode a
  refine ⟨fun i ↦ extract (usage (Z i).y) (rate (Z i).x),bitData_iff.mpr ?_,?_⟩
  · exact Binary.map seed (r.pair use) fun _ a ↦ extractCode a.fst a.snd
  exact fun i ↦ improving (optimalDensity _ _ _ (h i))

theorem optimize : Optimize := fromStep step

end GroupOptimization.GeneralDeltaIP.Flow.Cone

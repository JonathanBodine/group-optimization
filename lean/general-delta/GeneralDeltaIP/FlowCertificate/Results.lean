import GeneralDeltaIP.FlowCertificate.Code

/-! # A polynomial list of unbalanced cuts for nonnegative binary prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

open Tariff GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem certificates : Certificates := by
  intro Ω src n m f c hs hg hc loc
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have graph := bitData_iff.mp hg
  obtain ⟨Z,h,z⟩ := Tariff.solve false seed graph (bitData_iff.mp hc)
    (fun i ↦ final_ok _ _ (loc i))
  refine ⟨fun i ↦ report (f i) (Z i),bitData_iff.mpr ?_,fun i ↦ report_valid (h i)⟩
  exact Binary.map seed (graph.pair z.fst) fun _ a ↦ reportCode (Z := Z) a.fst a.snd

end GroupOptimization.GeneralDeltaIP.Flow.Cone

import GeneralDeltaIP.FlowMoves.Graph

/-! # From residual improvement to optimization with prescribed balances -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Moves GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

theorem fromStep : FromStep := by
  intro step Ω src n m f d c hs hg hd hc
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have g := bitData_iff.mp hg
  have b := bitData_iff.mp hd
  have p := bitData_iff.mp hc
  have graph := Binary.map seed (g.pair b) fun _ a ↦ graphCodeDouble a.fst a.snd
  have cost := Binary.map seed (b.pair p) fun _ a ↦ weightsCode a.fst a.snd
  obtain ⟨z,hz,ok⟩ := circulation step seed graph cost
  let x := fun i ↦ first (unpack (n := n i) (m := m i) (z i))
  have hx : Binary src (fun i ↦ .integerVector (x i)) :=
    Binary.map seed (p.pair hz) fun _ a ↦ firstCode (n := n) (m := m) a.fst.len a.snd
  have flag := Binary.map seed ((g.pair b).pair hx) fun _ a ↦ checkCode a.fst.fst a.fst.snd a.snd
  refine ⟨fun i ↦ flux (f i) (x i) = d i,x,bitData_iff.mpr ?_,
    fun i ↦ recover _ _ _ _ (ok i).1 (ok i).2⟩
  refine (flag.pair hx).congr fun i ↦ ?_
  by_cases h : flux (f i) (x i) = d i <;> simp [h]

end GroupOptimization.GeneralDeltaIP.Flow.Cone

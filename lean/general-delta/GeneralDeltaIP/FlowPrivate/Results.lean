import GeneralDeltaIP.FlowPrivate.Menu

/-! # Binary-time extraction of a complete priced table and its physical witnesses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


open TrimodularIP.Margin

theorem privateTables : PrivateTables := by
  intro Ω src g n r p D b I c L γ seed mat rhs box cost lab labels valid ord
  have start := bitData_iff.mp seed
  have price := bitData_iff.mp cost
  have data := bitData_iff.mp lab
  obtain ⟨y,enc,ok⟩ := Query.batch (D := D) (b := b) (I := I) (c := c)
    (L := L) (γ := γ) start (bitData_iff.mp mat) (bitData_iff.mp rhs)
    (bitData_iff.mp box) price data (bitData_iff.mp labels) valid ord
  refine ⟨fun i ↦ Query.assemble (ok i),fun i j ↦ (y i (Query.idx (y i) j)).x,
    bitData_iff.mpr ?_,fun i ↦ Query.correct (valid i) (ok i)⟩
  exact Binary.map start (data.pair (price.pair enc)) fun _ h ↦
    Query.compact h.fst h.snd.fst h.snd.snd ok

end GroupOptimization.GeneralDeltaIP.FlowPrivate

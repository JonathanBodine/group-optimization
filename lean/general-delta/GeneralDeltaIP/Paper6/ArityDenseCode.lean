import GeneralDeltaChallenges.Paper6ArityDense
import GeneralDeltaIP.Paper6.ArityBatch

/-! # Sending an array of dense site rows to the batch reduction -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Matrix Function Polyhedra Binary PortMinor
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin

theorem denseCode : DenseCode := by
  intro Ω src k t h n B code
  have data := bitData_iff.mp code
  refine bitData_iff.mpr (Binary.map data.fst data fun E arg ↦ ?_)
  refine arg.fst.both (arg.snd.len.vec fun _ l i ↦ ?_)
  have row := (arg.snd.pull l).get (i := fun i ↦ i.2) i
  have P := row.snd.snd
  have sig := row.snd.fst
  refine row.fst.both (P.len.vec fun _ g j ↦ ?_)
  have f := (sig.pull g).get (i := fun i ↦ i.2) j
  have v := (P.pull g).get (i := fun i ↦ i.2) j
  refine v.len.vector fun _ k e ↦ ?_
  have a := (v.pull k).get (i := fun i ↦ i.2) e
  have yes := f.congr (y := fun i ↦ Value.bit (decide ((B i.1.1 i.1.2).positive i.2 = true)))
    fun _ ↦ by simp
  refine ((yes.pull k).ite a a.negQ).congr fun i ↦ ?_
  simp [Dense.raw,Stable.Box.act,apply_ite Value.rat]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

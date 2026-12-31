import GeneralDeltaIP.FlowPiece.Tags
import GeneralDeltaIP.FlowPiece.Flags

/-! # Computing a single correction for an entire ordered piece -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open TrimodularIP.Margin Atlas
open scoped Classical

theorem piece : Piece := by
  intro r G _ g e H P M B Ω src J E R A b X Y hs hj ha hx hy ready full pos good edge
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hj
  have input := bitData_iff.mp ha
  have x := bitData_iff.mp hx
  have y := bitData_iff.mp hy
  let n := fun i ↦ (J i).n
  let D := fun i ↦ X i \ Y i
  have ex (i) : ∃ o, D i ⊆ (A i).close o := (edge i).2.2.2
  let o := fun i ↦ Code.center (ex i)
  let σ := fun i ↦ Code.chooseSum e (A i) (o i) (D i)
  let π := fun i ↦ (A i).potential (o i) (D i) (σ i)
  let U := fun i j ↦ (A i).mask (X i) (Y i) ((J i).A j)
  have num : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map seed data fun _ h ↦ h.snd.snd.fst.fst.snd.len
  have bits := Binary.map seed (x.pair y) fun _ h ↦ Code.difference h.fst h.snd
  have key := Binary.map seed (input.pair bits) fun _ h ↦ Code.centerCode h.fst h.snd ex
  have args := (num.pair input).pair (bits.pair key)
  have common := Binary.map seed args fun _ h ↦
    Code.common h.fst.fst h.fst.snd h.snd.fst h.snd.snd
  have pots := Binary.map seed (args.pair common) fun _ h ↦
    Code.potentials h.fst.fst.fst h.fst.fst.snd h.fst.snd.fst h.fst.snd.snd h.snd
  refine ⟨π,σ,U,pots.finish,common.finish,?_,fun i ↦ pieceData (ready i) (full i)
    (good i) (pos i) (Code.center_spec (ex i)) (Code.chooseSum_spec e (A i) (o i) (D i))⟩
  refine bitData_iff.mpr (Binary.map seed ((num.pair input).pair ((x.pair y).pair data))
    fun _ h ↦ ?_)
  have paths := h.snd.snd.fst.fst
  refine paths.len.vec fun _ l j ↦ ?_
  exact Code.maskCode (T := fun i : Steps (fun i ↦ (J i).s) ↦ (J i.1).A i.2)
    (h.fst.fst.pull l) (h.fst.snd.pull l) (h.snd.fst.fst.pull l) (h.snd.fst.snd.pull l)
    ((paths.pull l).get (i := fun i ↦ i.2) j)

end GroupOptimization.GeneralDeltaIP.Flow.Tables

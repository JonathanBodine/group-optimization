import GeneralDeltaIP.ValueRec.Core
import GeneralDeltaIP.BranchValue.Results
import GeneralDeltaIP.StableRecover.Results

/-! # Ordinary stable-set pricing with a fixed odd-walk packing bound

The only recursive calls are on the graph after deleting the touched
region and the selected vertices' neighbors. All other computations
pass through the same fractional-core and shortlist interfaces.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open GroupSFM.Machine TrimodularIP.Margin

theorem shortlistCode : ShortlistCode := shortlistOfTrials trialList

theorem ValueRec.step {r : ℕ} (code : ValueAt r) : ValueRec.OnCore (r+1) := by
  intro Ω src n G A w arg pack sat
  obtain ⟨m,a,spec,data⟩ := scanCode trialList (r+1) (G := G) (A := A) (w := w)
    arg.fst arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd pack sat
  let C := fun i ↦ ∃ j, (a i j).ready
  refine Binary.split (C := C) (anyReady arg.fst data) ?_ ?_
  · let π := Subtype.val (p := C)
    exact readyValue code (arg.pull π) (data.pull π) (fun i ↦ pack i.1)
      (fun i ↦ spec i.1) (fun i ↦ i.property)
  · let π := Subtype.val (p := fun i ↦ ¬ C i)
    exact ValueRec.half (arg.pull π) (fun i ↦ spec i.1) (fun i ↦ i.property)

theorem ordinaryValue : OrdinaryValue := by
  intro r
  induction r with
  | zero => exact ValueRec.lift ValueRec.base
  | succ _ ih => exact ValueRec.lift (ValueRec.step ih)

theorem ordinary : Ordinary := recover ordinaryValue

end GroupOptimization.GeneralDeltaIP.Stable

import GeneralDeltaChallenges.PathShiftCode
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.SmallSets.Results

/-! # Trial inputs for bounded deletions of basis rows -/

namespace GroupOptimization.GeneralDeltaIP.PathShift

open Matrix GroupSFM GroupSFM.Machine BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {S : ∀ i, Finset (Fin (r i))}

theorem rowsCode (data : SP E (fun i ↦ matrix (A i))) (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ matrix (rows (A i) (S i))) := by
  have ids := mask.orderedIndices (r := fun i ↦ (S i).card) fun _ ↦ rfl
  refine mask.card.vec fun _ l j ↦ ?_
  have key := (ids.pull l).get (i := fun i ↦ i.2) j
  exact (data.pull l).get (i := fun i ↦ (S i.1).orderEmbOfFin rfl i.2) key

private theorem omittedCode (t : ℕ) {a : ∀ i, Fin (count (r i) t)}
    (size : SP E (fun i ↦ .idx (r i))) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .mask (omitted (r i) t (a i))) := by
  have code := Stable.smallCode t (L := fun i ↦ Stable.Numbering.fin (r i)) (a := a) size idx
  refine code.congr fun i ↦ ?_
  apply congrArg (Value.vec (r i))
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private theorem remaining (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (S i)ᶜ) := by
  refine mask.len.mask fun _ l j ↦ ?_
  exact ((mask.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm

theorem trials : Trials := by
  intro t Ω E r n A arg
  have mat := (basisCode arg.snd.fst arg.snd.snd).2.2
  refine (Stable.smallCount t mat.len).vec fun D l j ↦ ?_
  have mask := omittedCode t (E := D) (r := fun i ↦ (keys (A i.1)).card)
    (a := fun i ↦ i.2) (mat.len.pull l) j
  have main := rowsCode (mat.pull l) (remaining mask)
  have aux := rowsCode (mat.pull l) mask
  exact ((arg.fst.pull l).both ((arg.snd.fst.pull l).both main)).both aux

end GroupOptimization.GeneralDeltaIP.PathShift

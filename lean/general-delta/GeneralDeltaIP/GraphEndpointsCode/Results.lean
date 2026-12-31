import GeneralDeltaChallenges.GraphEndpoints
import GeneralDeltaIP.ForestParentCode.Results

/-! # Reading the first two occupied column indices of each integer row -/

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open GroupSFM GroupSFM.Machine ForestCode
open scoped Classical

private theorem sitesCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {w : ∀ i, Fin (n i) → ℤ} (data : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .mask (sites (w i))) := by
  refine (data.len.add (Run.one E)).mask fun _ l j ↦ ?_
  have hit := (data.len.pull l).any (R := fun (i : Steps (fun u ↦ n u + 1)) k ↦
    w i.1 k ≠ 0 ∧ k.castSucc = i.2) ?_
  · exact hit.iff fun i ↦ by simp [sites,support]
  intro F p k
  have nonzero := (((data.pull (p.trans l)).entry k).eqQ (Run.zeroQ F)).neg
  refine (nonzero.conj (k.eq (j.pull p))).iff fun i ↦ ?_
  rw [Fin.ext_iff,Fin.val_castSucc,Int.cast_eq_zero]

theorem endpointsCode : EndpointsCode := by
  intro Ω E m n A data
  constructor
  · refine data.len.vec fun _ l e ↦ ?_
    have row := (data.pull l).get (i := fun i ↦ i.2) e
    exact preferCode (x := fun i : Steps m ↦ Fin.last (n i.1)) row.len (sitesCode row)
  refine data.len.vec fun _ l e ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) e
  have mask := sitesCode row
  have last : SP _ (fun i : Steps m ↦ .idx (Fin.last (n i.1)).val) := row.len
  exact preferCode last (mask.erase (preferCode last mask))

end GroupOptimization.GeneralDeltaIP.GraphGuide

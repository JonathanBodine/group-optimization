import GeneralDeltaChallenges.PortEncode
import GeneralDeltaIP.PortProgram.Results

/-! Reading the two channel rows and applying a common column sign mask. -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem matCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
    (h : SP E (fun i ↦ integral (A i))) : SP E (fun i ↦ .integerMatrix (A i).mat) := by
  refine ((h.fst.prepend h.snd.snd).prepend h.snd.fst).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem alterRow {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {a : ∀ i, Fin (n i) → ℤ} {X : ∀ i, Set (Fin (n i))}
    (v : SP E (fun i ↦ .integerVector (a i))) (mask : SP E (fun i ↦ .mask (X i).toFinset)) :
    SP E (fun i ↦ .integerVector (fun j ↦ if j ∈ X i then -a i j else a i j)) := by
  refine mask.len.vector fun _ l j ↦ ?_
  have x := (v.pull l).entry j
  refine (((mask.pull l).mem j).ite x.negQ x).congr fun i ↦ ?_
  by_cases h : i.2 ∈ X i.1 <;> simp [h]

theorem alterCode : AlterCode := by
  intro Ω E n r A X data mask
  have rows : SP E (fun i ↦ .integerMatrix ((A i).alter (X i)).T) := by
    refine data.fst.len.vec fun _ l j ↦ ?_
    exact alterRow (a := fun i : Steps r ↦ (A i.1).T i.2)
      ((data.fst.pull l).get (i := fun i ↦ i.2) j) (mask.pull l)
  exact rows.both ((alterRow (a := fun i ↦ (A i).a) data.snd.fst mask).both
    (alterRow (a := fun i ↦ (A i).b) data.snd.snd mask))

end GroupOptimization.GeneralDeltaIP.PortChart

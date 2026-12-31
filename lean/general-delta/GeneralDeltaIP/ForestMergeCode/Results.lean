import GeneralDeltaChallenges.ForestCombine
import GeneralDeltaIP.ForestCutCode.Results
import GeneralDeltaIP.ForestRepresentative.Results

/-! # Recovering the signed incidence matrix from the merged form -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private theorem matrixCode {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {Q : ∀ i, Form (N i) (m i)}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    (forest : Known E T) (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i))) (form : SP E (fun i ↦ (Q i).output)) :
    SP E (fun i ↦ makeChart (fun v e ↦ (Q i).matrix (T i) (a i) (z i) e v)) := by
  refine forest.liveMask.len.vec fun _ l v ↦ (left.len.pull l).vector fun F k e ↦ ?_
  have active := ((forest.liveMask.pull l).mem v).pull k
  have p := (left.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have q := (right.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have x := (form.snd.fst.pull (k.trans l)).entry e
  have y := (form.snd.snd.pull (k.trans l)).entry e
  have first := ((v.pull k).eqFin p).ite x (Run.zeroQ F)
  have last := ((v.pull k).eqFin q).ite y (Run.zeroQ F)
  have h : SP F (fun i ↦ .rat (if i.1.2 = a i.1.1 i.2 then (Q i.1.1).x i.2 else 0)) :=
    first.congr fun _ ↦ by split <;> rfl
  have g : SP F (fun i ↦ .rat (if i.1.2 = z i.1.1 i.2 then (Q i.1.1).y i.2 else 0)) :=
    last.congr fun _ ↦ by split <;> rfl
  refine (active.ite (h.addQ g) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases hv : i.1.2 ∈ live (T i.1.1) <;> simp [Form.matrix,incidence,hv]
  split_ifs <;> rfl

theorem mergeCode_of (machine : RepairCode) : MergeCode := by
  intro Ω E N m T D P forest data mask
  have terms := terminalCode forest data mask
  have reps := representativeCode forest terms
  exact matrixCode (Q := fun i ↦ (D i).merge (T i) (P i))
    forest data.u data.v (machine forest data terms reps)

end GroupOptimization.GeneralDeltaIP.ForestCode

import GeneralDeltaChallenges.SignCode
import GroupOptimization.Minimization.Masks
import GroupOptimization.Minimization.Vectors
import TrimodularIP.SearchCode.BoxCode

/-! # Constructing the masked matrix for a relative sign test -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)}

private theorem maskCode (data : SP E (fun i ↦ .integerMatrix (B i)))
    (support : SP E (fun i ↦ .mask (S i)))
    (left : SP E (fun i ↦ .idx (a i).val)) (right : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .integerMatrix (mask (S i) (a i) (b i) (B i))) := by
  refine data.len.vec fun _ l v ↦ (support.len.pull l).vector fun F k j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) v
  have orig := (row.pull k).entry j
  have ok := ((support.pull (k.trans l)).mem j).neg.disj
    ((j.eqFin (left.pull (k.trans l))).disj (j.eqFin (right.pull (k.trans l))))
  refine (ok.ite orig (Run.zeroQ F)).congr fun i ↦ ?_
  simp only [mask,Matrix.of_apply,allowed]
  split <;> simp [*]

theorem trialCode : TrialCode := by
  intro Ω E r n B S a b t data support left right
  change SP E (fun i ↦ .mask (S i)) at support
  have top : SP E (fun i ↦ .integerVector (write (S i) (Pi.single (b i) t))) := by
    refine support.len.vector fun F l j ↦ ?_
    have hit := (support.pull l).mem j
    have same := j.eqFin (right.pull l)
    by_cases hz : t = 0
    · refine (hit.ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
      by_cases h : i.2 ∈ S i.1 <;> simp [write,hz,h]
    refine (hit.ite (same.ite (Run.oneQ F).negQ (Run.oneQ F)) (Run.zeroQ F)).congr fun i ↦ ?_
    by_cases h : i.2 ∈ S i.1 <;> simp [write,h]
    by_cases g : i.2 = b i.1 <;> simp [g,hz]
  have stacked : SP E (fun i ↦ .integerMatrix (stack (B i) (write (S i) (Pi.single (b i) t)))) := by
    refine (data.prepend top).congr fun i ↦ congrArg (Value.vec _) ?_
    funext j
    cases j using Fin.cases <;> rfl
  exact maskCode stacked support left right

end GroupOptimization.GeneralDeltaIP.SignTable

import GeneralDeltaChallenges.ActualCode
import GroupOptimization.Minimization.Masks
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Testing the listed relations on every actual vertex -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem keepCode {Ω : Type} {E : Env Ω} {N m b : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {B : ∀ i, Matrix (Fin (b i)) (Fin (N i)) ℤ}
    (size : SP E (fun i ↦ .idx (m i)))
    (data : SP E (fun i ↦ .integerMatrix (A i)))
    (rels : SP E (fun i ↦ .integerMatrix (B i))) :
    SP E (fun i ↦ .mask (keep (A i) (relations (B i)))) := by
  have matrix : SP E (fun i ↦ .mat (overQ (A i))) := data
  have rows : SP E (fun i ↦ .mat (overQ (B i))) := rels
  refine size.mask fun _ l v ↦ ?_
  have col := (matrix.pull l).matrixColumn v
  refine ((rels.len.pull l).all (R := fun i j ↦
    (overQ (A i.1)).col i.2 ⬝ᵥ (overQ (B i.1)).row j = 0) ?_).iff ?_
  · intro D r j
    have row := (rows.pull (r.trans l)).get (i := fun i ↦ i.2) j
    exact ((col.pull r).dot row).eqQ (Run.zeroQ D)
  intro i
  simp [keep,relations,overQ]

end GroupOptimization.GeneralDeltaIP.Actual

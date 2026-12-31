import GeneralDeltaChallenges.RegularCutCode
import GeneralDeltaIP.RegularCrossing.Results
import GeneralDeltaIP.RegularCutFormula.Results
import GeneralDeltaIP.RegularRect.Results
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.PathAttach.Results

/-! # The symmetric display of all binary cut orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem display : Display := by
  intro n r A
  obtain ⟨normal,eq⟩ := sweep A
  constructor
  · intro S
    rw [← eq,cutFormula _ normal,← crossing _ normal]
    rfl
  rw [boundary,transpose_add,transpose_transpose,add_comm]

theorem boundaryCode : BoundaryCode := by
  intro Ω E r n A arg
  have mat := tableCode (A := A) arg.snd.fst arg.snd.snd
  have tr := transposeCode mat arg.snd.fst
  refine mat.len.vec fun _ t j ↦ ?_
  have d := difference ((mat.pull t).get (i := fun i ↦ i.2) j)
    ((tr.pull t).get (i := fun i ↦ i.2) j)
  refine d.congr fun i ↦ ?_
  rw [sub_eq_add_neg,PathCube.minus]
  rfl

theorem rectCode : RectCode := by
  intro Ω E n B S T mat hs ht
  have h : SP E (fun i ↦ matrix (subrect (B i) (S i) (T i))) := by
    refine mat.len.vec fun _ t i ↦ ?_
    have row := (mat.pull t).get (i := fun i ↦ i.2) i
    have inside := (hs.pull t).mem i
    refine row.len.vec fun _ l j ↦ ?_
    have bit := (row.pull l).get (i := fun i ↦ i.2) j
    have marked := (inside.pull l).conj ((ht.pull (l.trans t)).mem j)
    refine (marked.conj bit).iff fun w ↦ ?_
    simp only [subrect,of_apply]
    split <;> grind
  have dim := (basisCode (A := fun i ↦ subrect (B i) (S i) (T i)) mat.len h).1
  exact ⟨h,dim.congr fun _ ↦ congrArg Value.idx (rectangle ..)⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular

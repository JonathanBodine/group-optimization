import GeneralDeltaIP.Paper6.WingOutput
import GeneralDeltaIP.Paper6.WingValid

/-! # Computing a valid chart, pointwise for every potential -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra PortMap PortMinor Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin
open PathTest (points)
open scoped Classical

theorem wingCode : WingCode := by
  intro Ω src n p v B u w seed data left right valid info onto
  have model i := (valid i).model (0 : Fin 0 → ℚ) 0 (fun _ ↦ rfl) (fun _ ↦ rfl)
  have tu i := (private_rows (model i)).1
  have full (i) : LinearIndependent ℚ (overQ (B i).T).row := (private_rows (model i)).2
  have result i := Wing.issue (model i) (valid i).linked (Wing.greedy (tu i) (full i))
    (u i) (w i) (fun x ↦ (info i x).1) (onto i)
  choose R eq ok using result
  refine ⟨R,bitData_iff.mpr ?_,ok⟩
  have arg := (bitData_iff.mp data).pair ((bitData_iff.mp left).pair (bitData_iff.mp right))
  refine Binary.map (bitData_iff.mp seed) arg fun E d ↦ ?_
  have table : SP E (fun i ↦ .integerMatrix (B i).T) := d.fst.fst.fst
  have a : SP E (fun i ↦ .integerVector (B i).a) := d.fst.fst.snd.fst
  have b : SP E (fun i ↦ .integerVector (B i).b) := d.fst.fst.snd.snd
  obtain ⟨matrix,pivot⟩ := Wing.chartCode (A := fun i ↦ (B i).T) a.len table tu full
  exact (Wing.outputCode (A := fun i ↦ (B i).T) (J := fun i ↦ Normal.cols (full i))
    (U := u) (W := w) matrix pivot a b d.snd.fst d.snd.snd).congr fun i ↦ (eq i).symm

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

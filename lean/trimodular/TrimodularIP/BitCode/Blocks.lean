import TrimodularIP.BitCode.Batch
import TrimodularIP.BitCode.Rows

/-!
# Solving the row problem at an input-dependent budget
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (I : Job)

def packed := Value.pair I.src (budget I.m I.K)

theorem dynamic : Procedure packed ok := by
  have h : Binary packed packed := Certificates.Act.arg _ rfl
  have p : Binary packed (fun j ↦ j.start.padded) :=
    (h.fst.seq startCode).pair h.snd
  exact finish h.fst ((Node.dynamic.pull start).pre p)

end GroupOptimization.TrimodularIP.Nearby.Job

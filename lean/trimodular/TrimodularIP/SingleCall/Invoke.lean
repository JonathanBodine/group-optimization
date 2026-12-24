import TrimodularIP.SingleCall.Measured

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

/-- Dispatch on the computed tag. Only the active branch needs a solver,
charged at the dimensions and register width of its actual query. -/
theorem Once.run {Ω : Type} {E : Env Ω} {b : Ω → ℕ} {P : Ω → Value → Prop}
    (h : Once E b P) (hb : Time E.N b) (arg : Act E E.src) (solve : UnitBox.BinarySolver) :
    Computes E P := by
  refine h.byMeasured hb arg ?_
  intro C x input valid dim
  obtain ⟨code,d,e,run⟩ := solve
  exact subroutine input dim fun i ↦
    run (x i).X (x i).w (valid i).2.2.1 (valid i).2.2.2

end GroupOptimization.TrimodularIP.SingleCall

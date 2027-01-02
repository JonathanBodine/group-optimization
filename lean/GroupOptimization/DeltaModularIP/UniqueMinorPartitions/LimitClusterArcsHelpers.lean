import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitConsecutiveJumpHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

include recD

/-- Lift the arc to a comparison of fixed representatives by walking along the two lines. -/
theorem limitClusterArcs_aux_before {P Q : Fin p} (e : D.Earlier P Q) :
    Cross.before (limitConsecutiveJump_aux_pattern D) (.inl (P,0)) (.inl (Q,0)) := by
  have line (T : Fin p) := Cross.lineWalk _ (limitConsecutiveJump_aux_order D recD)
    _ _ (limitConsecutiveJump_aux_line D recD T) 0
  have const (x y : ReadingRole p) (hne : x.1 ≠ y.1) (a b : Bool) :
      D.M a x y = D.M b x y := by
    have h : ¬ Cross.spatial (limitConsecutiveJump_aux_pattern D) x y :=
      fun sp ↦ hne ((limitConsecutiveJump_aux_spatial D recD x y).mp sp).1
    have eq := (show ∀ s t : ZMod 2, s + t ≠ 1 → s = t by decide)
      (D.M false x y) (D.M true x y) h
    cases a <;> cases b <;> simp [eq]
  obtain ⟨ne,i,j,a,⟨jump,eq⟩|⟨jump,eq⟩⟩ := e
  · refine ⟨.inl (P,i),.inr (Q,j),(line P i).1.1,?_,(line Q j).2.2⟩
    intro s t
    rw [Cross.arc,limitConsecutiveJump_aux_inner,const (P,i) (Q,j) ne _ a,eq]
    exact (limitConsecutiveJump_aux_hits D _ _).mpr jump
  refine ⟨.inr (P,j),.inl (Q,i),(line P j).2.1,?_,(line Q i).1.2⟩
  intro s t
  rw [Cross.arc,limitConsecutiveJump_aux_inner,const (Q,i) (P,j) ne.symm _ a,eq]
  exact Ne.symm ((limitConsecutiveJump_aux_hits D _ _).mpr jump)

end
end GroupOptimization.DeltaModularIP
end

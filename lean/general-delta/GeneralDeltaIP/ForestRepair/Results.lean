import GeneralDeltaChallenges.ForestRepair
import GeneralDeltaIP.ForestResolve.Results

/-! # Four sign choices suffice on each active edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

theorem trial_sign (p : ℚ → ℚ → Prop) :
    polarity (trySigns p).1 ∧ polarity (trySigns p).2 := by
  unfold trySigns
  split_ifs <;> simp [polarity]

theorem trial_ok (p : ℚ → ℚ → Prop) (h : ∃ x y, polarity x ∧ polarity y ∧ p x y) :
    p (trySigns p).1 (trySigns p).2 := by
  unfold trySigns
  split_ifs with a b c
  · exact a
  · exact b
  · exact c
  obtain ⟨x,y,hx,hy,ok⟩ := h
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (a ok).elim
  · exact (b ok).elim
  · exact (c ok).elim
  exact ok

theorem repaired : Repaired := by
  intro N m D P T w K f parts clean
  let s := chooseRow D.r f
  have both (e) := trial_sign (passes D T K s e)
  refine ⟨⟨(voteWorks D.r f w.signed).1,fun e ↦ (both e).1,fun e ↦ (both e).2⟩,?_⟩
  intro e he
  exact trial_ok (passes D T K s e) (align T K _ f _ _ _ _ _ parts w.signed
    (w.seen e he) (w.left e) (w.right e) (clean e he))

end GroupOptimization.GeneralDeltaIP.ForestCode

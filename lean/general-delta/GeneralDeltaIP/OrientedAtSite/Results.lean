import GeneralDeltaChallenges.OrientedSite
import GeneralDeltaIP.OrientedCoordinates.Results

/-! # Reading changes across an oriented cut -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

theorem switched : Switched := by
  intro h k F d i j c a e same lt
  have leftLaw := cutLaw F d i c a
  have rightLaw := cutLaw F d j c e
  rw [← same] at rightLaw
  have alt : ∀ x y z : ZMod 2, x ≠ y ↔ (x = z ∧ y ≠ z) ∨ (x ≠ z ∧ y = z) := by
    decide
  rw [alt _ _ (early F d (track F i) c), leftLaw.1, rightLaw.2, leftLaw.2, rightLaw.1]
  exact or_iff_left (fun h ↦ (lt_trans h.1 lt).not_ge h.2.le)

theorem atSite : AtSite := by
  intro h k F d i c edge
  have ne : val F i (entry F d i) c ≠ val F i (!entry F d i) c := by
    unfold val Timed.reading
    cases entry F d i <;> simp [edge]
  have span := (switched F d i i c _ _ rfl (interval F d i i).1).mp ne
  exact ⟨(cutLaw F d i c _).1.mpr span.1, span⟩

end GroupOptimization.GeneralDeltaIP.Oriented

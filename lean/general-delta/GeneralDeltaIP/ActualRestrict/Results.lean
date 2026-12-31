import GeneralDeltaChallenges.ActualLift
import GeneralDeltaIP.GroundTest.Results

/-! # Touch counts and exact supports after grounding -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Finset Gain.Reading

theorem restrict : Restrict := by
  classical
  intro N m p a z S A support
  constructor
  · intro r
    apply card_le_card
    intro i hi
    have hit := (mem_filter.mp hi).2
    unfold dotProduct at hit
    obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hit
    change (A e i : ℚ) * r e ≠ 0 at ne
    have nz : A e i ≠ 0 := fun eq ↦ ne (by rw [eq,Int.cast_zero,zero_mul])
    exact mem_filter.mpr ⟨mem_univ i,e,((support e i).mp nz).2,
      fun eq ↦ ne (by rw [eq,mul_zero])⟩
  intro s simple root e i
  have kept : s i ∉ S := by
    intro gone
    have zero (j) : A j (s i) = 0 := by
      by_contra nz
      exact ((support j (s i)).mp nz).1 gone
    have killed := (criterion _ simple).mp root (Pi.single i 1) (by
      funext j
      simp [mulVec_single,zero])
    exact one_ne_zero (by simpa using congrFun killed i : (1 : ZMod 2) = 0)
  exact (support e (s i)).trans (and_iff_right kept)

end GroupOptimization.GeneralDeltaIP.Actual

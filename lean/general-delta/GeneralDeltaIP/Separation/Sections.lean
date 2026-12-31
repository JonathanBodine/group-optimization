import GeneralDeltaChallenges.Separation
import GeneralDeltaIP.Replication.Spectrum
import GeneralDeltaIP.Saturation.RankLoss
import GeneralDeltaIP.Cap.Descent

/-! # The two supported spaces as ordinary sections

Passing from labels in the range of each injection to the original
shore labels preserves cap and commutes with saturated reduction.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Separation

open Binary Saturation Replication

variable {K X Y : Type} [Field K]

theorem left_range (U : Submodule K (X ⊕ Y → K)) :
    left U = copies (sectionSpace U (Set.range Sum.inl)) (Set.rangeFactorization Sum.inl) := by
  ext x
  change leftIn K X Y x ∈ U ↔ _
  constructor
  · intro hx
    refine ⟨_, mem_sectionSpace.mpr ⟨_, hx, ?_, rfl⟩, rfl⟩
    funext j
    rcases j with ⟨i | i, hj⟩
    · exact False.elim (hj ⟨i, rfl⟩)
    · rfl
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, h0, rfl⟩ := mem_sectionSpace.mp hy
    suffices leftIn K X Y (fun i => u (.inl i)) = u by
      rw [← this] at hu
      exact hu
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (congrFun h0 ⟨.inr i, by simp⟩).symm

theorem right_range (U : Submodule K (X ⊕ Y → K)) :
    right U = copies (sectionSpace U (Set.range Sum.inr)) (Set.rangeFactorization Sum.inr) := by
  ext y
  change rightIn K X Y y ∈ U ↔ _
  constructor
  · intro hy
    refine ⟨_, mem_sectionSpace.mpr ⟨_, hy, ?_, rfl⟩, rfl⟩
    funext j
    rcases j with ⟨i | i, hj⟩
    · rfl
    · exact False.elim (hj ⟨i, rfl⟩)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, h0, rfl⟩ := mem_sectionSpace.mp hx
    suffices rightIn K X Y (fun i => u (.inr i)) = u by
      rw [← this] at hu
      exact hu
    funext j
    cases j with
    | inl i => exact (congrFun h0 ⟨.inl i, by simp⟩).symm
    | inr i => rfl

theorem of_cap_one [Fintype X] [Fintype Y] {L : Submodule ℚ (X ⊕ Y → ℚ)}
    (h : Cap.AtMost L 1) :
    Exact L ∧ Cap.AtMost (left L) 1 ∧ Cap.AtMost (right L) 1 := by
  classical
  have hl : Function.Surjective (Set.rangeFactorization (Sum.inl : X → X ⊕ Y)) :=
    Set.rangeFactorization_surjective
  have hr : Function.Surjective (Set.rangeFactorization (Sum.inr : Y → X ⊕ Y)) :=
    Set.rangeFactorization_surjective
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [left_range, left_range, modTwo_copies hl, modTwo_sectionSpace_of_atMost_one h]
  · rw [right_range, right_range, modTwo_copies hr, modTwo_sectionSpace_of_atMost_one h]
  · rw [left_range, atMost_copies_iff hl]
    exact h.sectionSpace _
  · rw [right_range, atMost_copies_iff hr]
    exact h.sectionSpace _

end GroupOptimization.GeneralDeltaIP.Separation

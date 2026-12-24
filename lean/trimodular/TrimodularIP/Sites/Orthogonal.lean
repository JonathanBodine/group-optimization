import TrimodularIP.Sites.MarkRounding
import TrimodularIP.Representatives.Coordinates

/-! A primitive dependence of the positions has unit entries on its
support. Deleting one entry leaves independent positions, and their
isolating circuits certify divisibility of every coefficient by the
deleted entry. This lets us round in the dual after any restriction. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

theorem UnitSpace.dual (hv : UnitSpace V) : UnitSpace (orth V) := by
  refine ⟨hv.stable.orth, fun q hq i ↦ ?_⟩
  by_cases hi : q i = 0
  · simp [hi]
  let S := support (realVec q) \ {i}
  have hind : IndependentPositions V S := by
    intro w hw he
    apply elementary_zero hq.elementary (show w ∈ orth V from he) (hw.trans Set.sdiff_subset)
      (i := i) (by simpa)
    by_contra h
    exact (hw h).2 rfl
  have hd : (q i).natAbs ∣ univ.gcd (fun j ↦ (q j).natAbs) := by
    apply Finset.dvd_gcd
    intro j _
    by_cases hj : q j = 0
    · simp [hj]
    by_cases hji : j = i
    · simp [hji]
    obtain ⟨p, hp, hn, hz⟩ := hind.circuit hv.stable (show j ∈ S from ⟨by simpa, hji⟩)
    have he := hq.elementary.mem _ hp.elementary.mem
    rw [realVec_dot, Int.cast_eq_zero] at he
    have hh : q i * p i + q j * p j = 0 := by
      rw [← sum_pair (f := fun k ↦ q k * p k) (Ne.symm hji)]
      refine Eq.trans (sum_subset (subset_univ _) ?_) he
      intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      by_cases h : q k = 0
      · simp [h]
      · simp [hz k ⟨by simpa, hk.1⟩ hk.2]
    have hu := abs_le.mp (hv.unit p hp j)
    rcases (show p j = 1 ∨ p j = -1 by omega) with h | h
    · rw [h, mul_one] at hh
      rw [show q j = -(q i * p i) by omega, Int.natAbs_neg, Int.natAbs_mul]
      exact dvd_mul_right _ _
    · rw [h, mul_neg_one] at hh
      rw [show q j = q i * p i by omega, Int.natAbs_mul]
      exact dvd_mul_right _ _
  rw [hq.primitive] at hd
  have := Nat.eq_one_of_dvd_one hd
  rw [← Int.natCast_natAbs, this, Int.ofNat_one]

end GroupOptimization.TrimodularIP.Sites

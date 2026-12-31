import GeneralDeltaIP.TrialList.Capture

/-! # The same list suffices for all near-optimal stable sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open WalkLP Scan

theorem trialList : TrialList := by
  intro V _ L G A w Z r pack sat cert
  refine ⟨valid L cert,fun _ h ↦ nonnegative cert h,?_,?_⟩
  · intro none
    obtain ⟨T,sub,free,le⟩ := paidGap G A w r pack sat Z cert
    change (Z.q : ℤ) * deficit w A T ≤ _ at le
    have nn := nonnegative cert free
    by_cases pos : 0 < ∑ z, amount Z z
    · have p : 0 ≤ (r : ℤ) * ∑ z, amount Z z :=
        mul_nonneg (Int.natCast_nonneg r) pos.le
      have bound : (Z.q : ℤ)*deficit w A T ≤ 2*((48*r : ℕ) : ℤ) * ∑ z, amount Z z := by
        norm_num
        linarith only [le,p]
      obtain ⟨i,hi,_⟩ := capture L cert free pos bound
      exact (none ⟨i,hi⟩).elim
    have hz := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 32 * (r:ℤ) by positivity) (le_of_not_gt pos)
    have den : 0 < (Z.q : ℤ) := by exact_mod_cast cert.denom
    refine ⟨T,sub,free,le_antisymm ?_ nn⟩
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact le.trans hz) den
  · intro h S ind good
    exact cover L cert pack sat ind good (positive L cert h)

end GroupOptimization.GeneralDeltaIP.Stable

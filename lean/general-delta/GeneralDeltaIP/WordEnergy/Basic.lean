import GeneralDeltaChallenges.Halving
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Squared gain under a fractional exchange

The loss in the sum of the two squared norms is an explicit
positive multiple of the squared norm of the transfer.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

def energy {r : ℕ} (v : Fin r → ℤ) : ℤ := ∑ i, v i ^ 2

variable {r : ℕ} {v w t : Fin r → ℤ}

theorem energy_pos (hne : t ≠ 0) : 0 < energy t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem energy_exchange {J : ℤ} (he : v - w = J • t) :
    energy v + energy w - (energy (v - t) + energy (w + t)) = 2 * (J - 1) * energy t := by
  simp only [energy,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : v i - w i = J * t i := congrFun he i
  rw [Pi.sub_apply,Pi.add_apply,sub_eq_iff_eq_add.mp hi]
  ring

theorem energy_decrease {J : ℕ} (hJ : 1 < J) (hne : v ≠ w) (he : v - w = (J : ℤ) • t) :
    energy (v - t) + energy (w + t) < energy v + energy w := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (he.trans (smul_zero _)))
  rw [← sub_pos,energy_exchange he]
  exact mul_pos (mul_pos (by decide) (by omega)) (energy_pos ht)

end GroupOptimization.GeneralDeltaIP.Gain

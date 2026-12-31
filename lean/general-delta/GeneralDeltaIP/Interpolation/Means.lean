import GeneralDeltaIP.Penalty.Convex
import Mathlib.Tactic.Ring

/-! # Rescaling a convex mixture and enforcing the original box -/

namespace GroupOptimization.GeneralDeltaIP.Gain

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

theorem weighted_const (hw : ∑ i, w i = 1) (a : ℝ) : ∑ i, w i * a = a := by
  rw [← Finset.sum_mul,hw,one_mul]

theorem centered {S : ℕ} {a : ℤ} {u v : ι → ℤ} (hS : 0 < S)
    (hw : ∑ i, w i = 1) (hm : ∑ i, w i * (u i : ℝ) = a)
    (hu : ∀ i, u i = a + (S : ℤ) * v i) :
    ∑ i, w i * (v i : ℝ) = 0 := by
  have h : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  refine (mul_eq_zero.mp (show (S : ℝ) * ∑ i, w i * (v i : ℝ) = 0 from ?_)).resolve_left h
  calc
    _ = ∑ i, (w i * (u i : ℝ) - w i * (a : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hu]
      push_cast
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib,hm,weighted_const hw,sub_self]

theorem enforce_box {N : ℕ} {I : Box N} {c y : Fin N → ℤ} {x : ι → Fin N → ℤ}
    (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i) (hx : ∀ i, I.Contains (x i))
    (hy : (price I c y : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ)) :
    I.Contains y ∧ ((c ⬝ᵥ y : ℤ) : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ) := by
  have hb : (price I c y : ℝ) ≤ (norm c : ℝ) := by
    apply hy.trans
    refine le_trans ?_ (weighted_const hw (norm c)).le
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have ⟨he,hu⟩ := price_in I c (x i) (hx i)
    exact_mod_cast he.ge.trans hu
  have hi : I.Contains y := by
    by_contra hn
    exact (price_out I c y hn).not_ge (by exact_mod_cast hb)
  rw [(price_in I c y hi).1] at hy
  exact ⟨hi,hy⟩

end GroupOptimization.GeneralDeltaIP.Gain

import GeneralDeltaChallenges.GainHull
import Mathlib.Tactic.Linarith

/-! # Width left in a central lattice slice

Complete a nonzero integer row on the last n coordinates by rounding
the coefficient of the first coordinate. The rounding loss is at most
half the width of that coordinate, which is at most three quarters of D.
The affine section then costs a factor of four.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Flat

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {D : ℝ}

theorem tail_reading (k : ℤ) (b : Fin n → ℤ) (x : Fin (n+1) → ℝ) :
    realGain (Fin.cons k b) ⬝ᵥ x = (k : ℝ) * x 0 + realGain b ⬝ᵥ (x ∘ Fin.succ) := by
  rw [dotProduct,Fin.sum_univ_succ]
  simp [realGain,dotProduct]

theorem tail_width (wide : Wide S D)
    (short : ∀ x ∈ S, ∀ y ∈ S, x 0 - y 0 ≤ (3/2 : ℝ) * D)
    {e : Fin (n+1) → ℝ} {p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (diff : ∀ x ∈ S, ∀ y ∈ S, p x - p y =
      (1/4 : ℝ) • (x - y - (x 0 - y 0) • e)) :
    Wide ((fun x ↦ p x ∘ Fin.succ) '' S) (D/16) := by
  intro b hb
  let α := realGain b ⬝ᵥ (e ∘ Fin.succ)
  let k := round α
  have ne : (Fin.cons (-k) b : Fin (n+1) → ℤ) ≠ 0 := by
    intro h
    exact hb (funext fun i ↦ by simpa using congrFun h i.succ)
  obtain ⟨x,hx,y,hy,h⟩ := wide _ ne
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  have bound : |x 0 - y 0| ≤ 3/2 * D :=
    abs_le.mpr ⟨by linarith only [short y hy x hx],short x hx y hy⟩
  have loss : (x 0 - y 0) * (α - (k : ℝ)) ≤ (3/2 * D) * (1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul bound (abs_sub_round _) (abs_nonneg _) ((abs_nonneg _).trans bound)
  rw [tail_reading,Int.cast_neg,Pi.sub_apply] at h
  change D/16 ≤ realGain b ⬝ᵥ ((p x - p y) ∘ Fin.succ)
  rw [diff x hx y hy]
  change D/16 ≤ realGain b ⬝ᵥ ((1/4 : ℝ) •
    ((x - y) ∘ Fin.succ - (x 0 - y 0) • (e ∘ Fin.succ)))
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change D/16 ≤ 1/4 * (realGain b ⬝ᵥ ((x - y) ∘ Fin.succ) - (x 0 - y 0) * α)
  linarith only [loss,h]

end GroupOptimization.GeneralDeltaIP.Gain.Flat

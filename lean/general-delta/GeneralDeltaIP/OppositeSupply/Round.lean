import GeneralDeltaChallenges.Localization
import GeneralDeltaIP.BoxRound.Results

/-! # Rounding the weighted perturbation of a centre

Subtract a fraction 1/d of the total weighted lift. Its original
coordinates have load at most one, so the remaining point lies in the
unit interval there. Every coordinate of the rounded point differs
from the negative scaled total by at most C + 1.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OppositeSupply

open Matrix Finset Gain

variable {N n e d C k m : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}
  {σ : Fin 3 → Fin n} {t : Transfer}

theorem round_center (hd : 0 < d) (center : D.Center d C) (disj : Disjoint R B)
    {I : Type} [Fintype I] (f : I → Fin n → ℤ) (w : I → ℝ)
    (work : ∀ i, D.Work R (f i)) (trace : ∀ i, f i ∘ σ = t) (nn : ∀ i, 0 ≤ w i)
    (load : ∀ a, ∑ i, w i * (f i (D.π a) : ℝ) ≤ 1) :
    ∃ u : Fin n → ℤ, D.E *ᵥ u = 0 ∧ (∀ a, 0 ≤ u (D.π a) ∧ u (D.π a) ≤ 1) ∧
      (∀ j, |(u (σ j) : ℝ) + ((∑ i, w i) / d) * (t j : ℝ)| ≤ (C : ℝ) + 1) ∧
      ∀ a ∈ B, |(u a : ℝ)| ≤ (C : ℝ) + 1 := by
  obtain ⟨h, hk, margin, cap⟩ := center
  let v := ∑ i, w i • realGain (f i)
  have val (a) : v a = ∑ i, w i * (f i a : ℝ) := by
    simp [v, Finset.sum_apply, realGain]
  have vk : realMatrix D.E *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sum]
    apply sum_eq_zero
    intro i _
    rw [mulVec_smul, real_image, (work i).ker]
    ext
    simp [realGain]
  let x := h - (1 / (d : ℝ)) • v
  have ker : realMatrix D.E *ᵥ x = 0 := by
    unfold x
    rw [mulVec_sub, hk, mulVec_smul, vk, smul_zero, sub_zero]
  obtain ⟨u, hu, close⟩ := round_kernel D.tu D.full x ker
  have bound (a) : |(u a : ℝ) + 1 / (d : ℝ) * v a| ≤ (C : ℝ) + 1 := by
    have dist := abs_lt.mp (close a)
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at dist
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (cap a)]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · intro a
    have low : 0 ≤ v (D.π a) := by
      rw [val]
      exact sum_nonneg fun i _ ↦ mul_nonneg (nn i) (by exact_mod_cast (work i).pos a)
    have up : v (D.π a) ≤ 1 := by rw [val]; exact load a
    have pos : 0 ≤ 1 / (d : ℝ) := by positivity
    have dist := abs_lt.mp (close (D.π a))
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at dist
    have lower : -1 < (u (D.π a) : ℝ) := by
      linarith [(margin a).1, mul_le_mul_of_nonneg_left up pos]
    have upper : (u (D.π a) : ℝ) < 2 := by
      linarith [(margin a).2, mul_nonneg pos low]
    have l : -1 < u (D.π a) := by exact_mod_cast lower
    have r : u (D.π a) < 2 := by exact_mod_cast upper
    omega
  · intro j
    have eq : v (σ j) = (∑ i, w i) * (t j : ℝ) := by
      rw [val, sum_mul]
      exact sum_congr rfl fun i _ ↦ by rw [show f i (σ j) = t j from congrFun (trace i) j]
    have le := bound (σ j)
    rw [eq, ← mul_assoc, one_div, inv_mul_eq_div] at le
    exact le
  intro a ha
  have zero : v a = 0 := by
    rw [val]
    exact sum_eq_zero fun i _ ↦ by
      rw [(work i).on a (fun hr ↦ disjoint_left.mp disj hr ha), Int.cast_zero, mul_zero]
  simpa [zero] using bound a

end GroupOptimization.GeneralDeltaIP.Packing.OppositeSupply

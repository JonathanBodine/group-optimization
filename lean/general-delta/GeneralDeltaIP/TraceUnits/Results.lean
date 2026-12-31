import GeneralDeltaIP.TraceCircuit.Results

/-!
# Integral coordinates of lifted positive circuits

Rounding a lift with integral projection preserves every projected entry.
Faithfulness then fixes the entire lift. The circuit bound leaves only
zero and signed units as possible coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n}

private theorem same_projection (c : Coupled T E π) {y z : Fin n → ℝ}
    (hy : realMatrix E *ᵥ y = 0) (hz : realMatrix E *ᵥ z = 0)
    (eq : y ∘ π = z ∘ π) : y = z := by
  apply sub_eq_zero.mp
  apply c.faithful
  · rw [mulVec_sub, hy, hz, sub_self]
  · change y ∘ π - z ∘ π = 0
    rw [eq, sub_self]

private theorem integral_lift (c : Coupled T E π) {x : Fin N → ℤ} {y : Fin n → ℝ}
    (hy : realMatrix E *ᵥ y = 0) (proj : y ∘ π = realGain x) :
    ∃ z : Fin n → ℤ, y = realGain z := by
  obtain ⟨z, hz, near⟩ := round_kernel c.tu c.full y hy
  refine ⟨z, same_projection c hy ?_ ?_⟩
  · rw [real_image, hz]
    ext
    simp [realGain]
  · rw [proj]
    funext i
    have hi : y (π i) = (x i : ℝ) := congrFun proj i
    have err := near (π i)
    rw [hi] at err
    have diff : |x i - z (π i)| < 1 := by exact_mod_cast err
    rw [abs_lt] at diff
    have eq : x i = z (π i) := by omega
    simp [realGain, eq]

/-- Every coordinate of the lift, including an auxiliary trace, is zero
or a signed unit. The allowed support of the original circuit is arbitrary. -/
theorem Coupled.unit_lift {F : Finset (Fin N)} (c : Coupled T E π) {x : Fin N → ℤ}
    (hx : PositiveCircuit T F x) {y : Fin n → ℝ} (hy : realMatrix E *ᵥ y = 0)
    (proj : y ∘ π = realGain x) : ∀ i, y i = 0 ∨ |y i| = 1 := by
  have full : PositiveCircuit T univ x := ⟨⟨fun _ hi ↦ by simp at hi, hx.1.2⟩, hx.2⟩
  obtain ⟨u, hu, pu, bound⟩ := c.circuit full
  have eq := same_projection c hu hy (pu.trans proj.symm)
  obtain ⟨z, rfl⟩ := integral_lift c hy proj
  intro i
  have hi := bound i
  rw [eq] at hi
  change |(z i : ℝ)| ≤ 1 at hi
  have small : |z i| ≤ 1 := by exact_mod_cast hi
  have cases : z i = 0 ∨ |z i| = 1 := by
    rw [← abs_eq_zero]
    have := abs_nonneg (z i)
    omega
  unfold realGain
  exact_mod_cast cases

end GroupOptimization.GeneralDeltaIP.Gain

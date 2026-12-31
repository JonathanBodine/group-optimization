import GeneralDeltaIP.SiteConvexity.Compact

/-! # Reflection at an extremal representation

If a second feasible weight vector stays below twice the extremal one
coordinatewise, its reflection is feasible as well. Midpoint convexity
forces both to maximize the gap. The squared-weight tie breaker then
forces the two vectors to coincide.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Site

variable {r m : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin r → ℤ}
  {z y : Fin r → ℤ} {w u : ι → ℝ}

theorem Feasible.reflect (hw : Feasible m v z w) (hu : Feasible m v y u)
    (hle : ∀ i, u i ≤ 2 * w i) :
    Feasible m v ((2 : ℤ) • z - y) (fun i => 2 * w i - u i) := by
  refine ⟨fun i => sub_nonneg.mpr (hle i), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.1, hu.2.1]
    ring
  · intro j
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.2 j,
      hu.2.2 j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat]

private theorem energy_eq (h : energy u ≤ energy w)
    (h' : energy (fun i => 2 * w i - u i) ≤ energy w) : u = w := by
  have he : energy u + energy (fun i => 2 * w i - u i) =
      2 * energy w + 2 * ∑ i, (u i - w i)^2 := by
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext i
  have hi := Finset.single_le_sum (f := fun j => (u j - w j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

variable {F : (Fin r → ℤ) → ℤ}

theorem Optimal.rigid (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hu : Feasible m v y u) (hle : ∀ i, u i ≤ 2 * w i) : u = w := by
  let b := fun i => 2 * w i - u i
  let x := (2 : ℤ) • z - y
  obtain ⟨h₁, e₁⟩ := h.2 y u hu
  obtain ⟨h₂, e₂⟩ := h.2 x b (h.1.reflect hu hle)
  have hg : 2 * gap m F v z w ≤ gap m F v y u + gap m F v x b := by
    have hc : 2 * (F z : ℝ) ≤ (F x : ℝ) + F y := by
      exact_mod_cast hm x y z (sub_add_cancel _ _)
    have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)
    unfold gap b
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact energy_eq (e₁ (by linarith)) (e₂ (by linarith))

end GroupOptimization.GeneralDeltaIP.Gain.Site

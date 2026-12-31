import GeneralDeltaIP.CheapBias.Average
import GeneralDeltaIP.BiasBound.Results
import GeneralDeltaIP.EdgeMass.Results

/-! # A radius of small signed charge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

theorem cheapBias : CheapBias := by
  intro V _ G U A a g R C sub few inside nn guard pos μ h
  obtain ⟨t,lt,le⟩ := radiusBound pos h
    (fun i x y ↦ R.bias C i x + R.bias C i y) (biasBound R C sub few inside nn guard)
  exact ⟨t,lt,by rw [chargeSum]; exact le⟩

theorem Loads.price_nonneg (h : Loads G U μ) (a : V → ℤ) : 0 ≤ price μ a :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (h.nonneg x y) (by positivity)

theorem bias_cost (R : Roads G A a g) (C : Finset V) (sub : C ⊆ A) (few : C.card ≤ 4)
    (inside : A ⊆ U) (nn : Nonneg G U a) (guard : Guarded G U A a)
    (h : Loads G U μ) (hd : 0 < d) (le : 2*d ≤ g) :
    ∃ t < g, (d : ℚ) * (∑ x, mass μ x * R.bias C t x) ≤ 16 * price μ a := by
  obtain ⟨t,lt,cost⟩ := cheapBias R C sub few inside nn guard (by omega) μ h
  refine ⟨t,lt,?_⟩
  have bound : 2*(d : ℚ) ≤ g := by exact_mod_cast le
  have nonneg := h.price_nonneg a
  rcases le_total 0 (∑ x, mass μ x * R.bias C t x) with low | high
  · linarith [mul_le_mul_of_nonneg_right bound low]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) high).trans (by positivity)

end GroupOptimization.GeneralDeltaIP.Stable

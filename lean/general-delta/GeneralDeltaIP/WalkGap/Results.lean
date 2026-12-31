import GeneralDeltaChallenges.WalkGap
import GeneralDeltaIP.WeightedGap.Results
import GeneralDeltaIP.WalkPrice.Results
import GeneralDeltaIP.WalkDual.Results

/-! # Bounding the stable set deficit by the total routed flow -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open Matrix WalkLP

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}
variable {w : V → ℤ}

theorem Loads.eval (h : Loads G A μ) (sat : ∀ x, mass μ x = w x)
    (nn : Nonneg G A a) : price μ a = ((w ⬝ᵥ a : ℤ) : ℚ) := by
  have eq := chargeSum μ (fun x ↦ (a x : ℚ))
  simp only [sat] at eq
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, eq, price]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hz : μ x y = 0
  · simp [hz]
  obtain ⟨hx,hy,e⟩ := h.supported x y hz
  have p : (length a x y : ℤ) = a x + a y := Int.toNat_of_nonneg (nn hx hy e)
  exact congrArg (μ x y * ·) (by exact_mod_cast p)

theorem paidGap : PaidGap := by
  intro V _ G A w r pack h Z cert
  obtain ⟨μ,load,sat⟩ := h
  obtain ⟨nn,girth⟩ := priceWitness G A w Z cert
  obtain ⟨S,sub,ind,le⟩ := weightedGap G A r pack _ _ cert.pos nn girth μ load
  refine ⟨S,sub,ind,?_⟩
  rw [load.eval sat nn] at le
  simp only [total,sat] at le
  have bound : (Z.p : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤ 16 * r * (w ⬝ᵥ fares Z) := by
    exact_mod_cast le
  have cost := (routed G A w Z cert).2.2
  have hp : 0 < (Z.p : ℤ) := by exact_mod_cast cert.pos
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg Z.q),
    congrArg (fun t ↦ (r : ℤ) * t) cost]

end GroupOptimization.GeneralDeltaIP.Stable

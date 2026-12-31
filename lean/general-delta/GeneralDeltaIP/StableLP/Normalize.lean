import GeneralDeltaIP.StableLP.Rows

/-! # Normalizing the two scales of a stable-set certificate -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

noncomputable def multiplier (Z : Solution V) (r : Row V) : ℚ := Z.y r / (Z.q : ℚ)

variable {Z : Solution V} (h : (model G A w).Cert Z)

include h

theorem feasible_point : Feasible G A (point Z) := by
  apply (feasible_iff (w := w) _).mpr
  intro i
  have pos : 0 < (Z.p : ℚ) := by exact_mod_cast h.pos
  have bound : (((model G A w).A *ᵥ Z.x) i : ℚ) ≤ (Z.p : ℚ) * ((model G A w).b i : ℚ) := by
    exact_mod_cast (show _ ≤ (Z.p : ℤ) * (model G A w).b i from h.primal i)
  rw [mul_comm] at bound
  simpa [mulVec, dotProduct, point, ← mul_div_assoc, ← sum_div] using
    (div_le_iff₀ pos).mpr bound

theorem multiplier_nonneg (r : Row V) : 0 ≤ multiplier Z r := by
  exact div_nonneg (by exact_mod_cast (show 0 ≤ Z.y r from h.nonneg r)) (by positivity)

theorem dual_eq :
    ((model G A w).A.map (Int.castRingHom ℚ))ᵀ *ᵥ multiplier Z = fun i ↦ (w i : ℚ) := by
  funext i
  have pos : 0 < (Z.q : ℚ) := by exact_mod_cast h.denom
  have eq : (((model G A w).Aᵀ *ᵥ Z.y) i : ℚ) = (Z.q : ℚ) * (w i : ℚ) := by
    exact_mod_cast (show _ = (Z.q : ℤ) * w i from congrFun h.dual i)
  rw [mul_comm] at eq
  simpa [mulVec, dotProduct, multiplier, ← mul_div_assoc, ← sum_div] using
    (div_eq_iff pos.ne').mpr eq

theorem dual_value :
    multiplier Z ⬝ᵥ (fun i ↦ ((model G A w).b i : ℚ)) = profit w (point Z) := by
  have hp : 0 < (Z.p : ℚ) := by exact_mod_cast h.pos
  have hq : 0 < (Z.q : ℚ) := by exact_mod_cast h.denom
  have eq : (Z.q : ℚ) * ((w ⬝ᵥ Z.x : ℤ) : ℚ) =
      (Z.p : ℚ) * (((model G A w).b ⬝ᵥ Z.y : ℤ) : ℚ) := by
    exact_mod_cast h.tight
  rw [mul_comm, mul_comm (Z.p : ℚ)] at eq
  rw [dotProduct_comm]
  simpa [dotProduct, multiplier, profit, point, ← mul_div_assoc, ← sum_div] using
    (div_eq_div_iff hq.ne' hp.ne').mpr eq.symm

theorem dual_evaluation (x : V → ℚ) :
    multiplier Z ⬝ᵥ ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) = profit w x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dual_eq h]
  rfl

end GroupOptimization.GeneralDeltaIP.Stable.Relax

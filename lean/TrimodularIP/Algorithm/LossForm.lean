import TrimodularIP.Algorithm.Loss
import TrimodularIP.Algorithm.Inner

/-!
# Applying the price search after the shift or at the original vertex

The common/lost estimate is shared by the two branches. For the case
without a shift we set u = v and δ = 0.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Representatives
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {x u v z : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w y ℓ : Fin n → ℤ} {p t : ℤ} {b : X.Tight u → ℝ} {g δ : ℝ}

def lossForm (X : UnitBox ι n) (u v : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℤ) (D : Matrix (X.Tight v) (Fin n) ℤ)
    (b : X.Tight u → ℝ) (g δ : ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (row (lossRate b g δ)).comp (X.commonMap u v B) +
    (row (flags (X.fixedAt v))).comp (realMat D).mulVecLin

theorem lossForm_apply :
    X.lossForm u v B D b g δ z = lossRate b g δ ⬝ᵥ X.commonMap u v B z +
      flags (X.fixedAt v) ⬝ᵥ (realMat D *ᵥ z) := rfl

theorem Coordinates.loss_price (h : X.Coordinates v B D w p)
    (hb : 0 ≤ b) (hg : GapOK g δ) : ConePrice D (X.lossForm u v B D b g δ) := by
  intro z hz
  rw [lossForm_apply]
  exact add_nonneg (dotProduct_nonneg_of_nonneg (lossRate_nn hb hg) (h.common_nn hz))
    (dotProduct_nonneg_of_nonneg (flags_nn _) hz)

theorem OptimalPrices.loss_bound (hb : X.OptimalPrices u ℓ b) (h : X.Coordinates v B D w p)
    (hv : X.Feasible v) (hg : GapOK (gap ℓ t u) δ)
    (hx : X.Feasible x) (ht : (t : ℝ) ≤ realVec ℓ ⬝ᵥ x) :
    X.lossForm u v B D b (gap ℓ t u) δ (coordinatesOf B v x) ≤ 2 := by
  have hf (i) (hi : i ∈ X.fixedAt v) : (realMat D *ᵥ coordinatesOf B v x) i = 0 := by
    rw [h.position,ite_eq_left (hv.2 _ hi),hx.2 _ hi]
  rw [lossForm_apply,flags_zero hf,add_zero]
  exact lossRate_le hb.lower hg (h.common_nn (h.bounds hx).1)
    ((hb.common_bounds h hx).1.trans (sub_le_sub_left ht _))

theorem OptimalPrices.loss_split (hb : X.OptimalPrices u ℓ b)
    (h : X.Coordinates v B D w p) (hg : GapOK g δ) (hd : 0 ≤ δ)
    (hy : 0 ≤ realMat D *ᵥ realVec y) (hl : X.lossForm u v B D b g δ (realVec y) ≤ 1) :
    (∀ i ∈ X.fixedAt v, (realMat D *ᵥ realVec y) i = 0) ∧
    b ⬝ᵥ X.commonMap u v B (realVec y) + δ ≤ g := by
  rw [lossForm_apply] at hl
  exact ⟨flags_vanish hy ⟨D *ᵥ y,(realVec_mulVec ..).symm⟩ ((le_add_of_nonneg_left
    (dotProduct_nonneg_of_nonneg (lossRate_nn hb.lower hg) (h.common_nn hy))).trans hl),
    lossRate_budget hb.lower hg hd (h.common_nn hy) (h.common_integer y) ((le_add_of_nonneg_right
      (dotProduct_nonneg_of_nonneg (flags_nn _) hy)).trans hl)⟩

end GroupOptimization.TrimodularIP.UnitBox

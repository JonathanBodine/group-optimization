import TrimodularIP.Algorithm.LossForm

/-!
# Moving between the slab and the original box

At denominator three complemented loose slacks start at 1/3. Their full
interval [0,1] therefore corresponds to the slab [-1/3,2/3]. Fixed-row
equalities are imposed separately by the loss form.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {x u v z : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w y ℓ γ : Fin n → ℤ} {t : ℤ} {b : X.Tight u → ℝ} {δ : ℝ}

def slabs (X : UnitBox ι n) (v : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℤ) :=
  realMat (X.looseMatrix v) * (realMat B)⁻¹

theorem Coordinates.slab_iff (h : X.Coordinates v B D w 3) (i : X.Loose v) (z) :
    (-(1/3:ℝ) ≤ (X.slabs v B *ᵥ z) i ∧ (X.slabs v B *ᵥ z) i ≤ 2/3) ↔
    (0 ≤ X.slack (pointAt B v z) i.val ∧ X.slack (pointAt B v z) i.val ≤ 1) := by
  have ht := loose_thirds (X := X) (v := v) (by simpa using h.denom.2.1) i
  have he : (X.slabs v B *ᵥ z) i =
      (X.looseSign v i : ℝ) * (realMat X.Q *ᵥ ((realMat B)⁻¹ *ᵥ z)) i.val := by
    rw [slabs,← mulVec_mulVec]
    simp [mulVec,dotProduct,realMat,looseMatrix,Finset.mul_sum,mul_assoc]
  have hs : X.slack (pointAt B v z) i.val =
      X.slack v i.val + (realMat X.Q *ᵥ ((realMat B)⁻¹ *ᵥ z)) i.val := by
    rw [pointAt,slack,slack,mulVec_add,Pi.add_apply,add_assoc]
  rw [he,hs,looseSign]
  rcases ht with ht|ht <;> rw [ht] <;> norm_num <;> constructor <;>
    rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem Coordinates.in_slab (h : X.Coordinates v B D w 3) (hx : X.Feasible x) :
    InQ3 D (X.slabs v B) (coordinatesOf B v x) := by
  obtain ⟨hn,hu⟩ := h.bounds hx
  refine ⟨fun i ↦ ⟨hn i,hu i⟩,fun i ↦ (h.slab_iff i _).mpr ?_⟩
  rw [h.at_coordinates]
  exact hx.1 _

theorem OptimalPrices.cheap_target (hb : X.OptimalPrices u ℓ b)
    (h : X.Coordinates v B D w 3) (hv : X.Feasible v)
    (hg : GapOK (gap ℓ t u) δ) (hd : 0 ≤ δ) (hlost : X.lostMass u v b ≤ δ)
    (he : ∀ y : Fin n → ℤ, IntegralPoint (pointAt B v (realVec y)) ↔ TargetResidue γ y)
    (hy : InQ3 D (X.slabs v B) (realVec y)) (hc : TargetResidue γ y)
    (hl : X.lossForm u v B D b (gap ℓ t u) δ (realVec y) ≤ 1) :
    ∃ x, realVec x = pointAt B v (realVec y) ∧ X.Qualifies ℓ t x := by
  obtain ⟨x,hx⟩ := (he y).mpr hc
  obtain ⟨hf,hcost⟩ := hb.loss_split h hg hd (fun i ↦ (hy.1 i).1) hl
  have hq := h.box_point hv hy.1 hf (fun i ↦ (h.slab_iff i _).mp (hy.2 i))
  refine ⟨x,hx,by rw [hx]; exact hq,?_⟩
  have hbound := (hb.common_bounds h hq).2
  rw [h.coordinates_at,← hx,← cast_dot_chart] at hbound
  unfold gap at hcost
  exact_mod_cast (show (t : ℝ) ≤ ((ℓ ⬝ᵥ x : ℤ) : ℝ) by linarith)

end GroupOptimization.TrimodularIP.UnitBox

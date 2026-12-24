import TrimodularIP.Algorithm.Label
import TrimodularIP.Algorithm.OptimalPrices

/-!
# The label problem at a fractional LP optimum (Lemma 3.5)

Every integer feasible point gives a feasible label vector even if there
are loose rows. The reverse implication requires the loose bounds.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {u v x : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H y ℓ : Fin n → ℤ} {p t : ℤ} {b : X.Tight v → ℝ}

def pointAt (B : Matrix (Fin n) (Fin n) ℤ) (v z : Fin n → ℝ) : Fin n → ℝ :=
  v + (realMat B)⁻¹ *ᵥ z

def vertexLabel (X : UnitBox ι n) (v : Fin n → ℝ)
    (D : Matrix (X.Tight v) (Fin n) ℤ) (w H : Fin n → ℤ) (p : ℤ) : Label (X.Tight v) n :=
  ⟨D,X.fixedAt v,H,p,-(H ⬝ᵥ w)⟩

theorem Coordinates.det_ne (h : X.Coordinates v B D w p) : B.det ≠ 0 :=
  abs_pos.mp (h.det.trans_gt h.denom.1)

theorem Coordinates.at_coordinates (h : X.Coordinates v B D w p) (x : Fin n → ℝ) :
    pointAt B v (coordinatesOf B v x) = x := by
  rw [pointAt,coordinatesOf,mulVec_mulVec,nonsing_inv_mul _ (det_isUnit h.det_ne),
    one_mulVec,add_sub_cancel]

theorem Coordinates.coordinates_at (h : X.Coordinates v B D w p) (z : Fin n → ℝ) :
    coordinatesOf B v (pointAt B v z) = z := by
  rw [coordinatesOf,pointAt,add_sub_cancel_left,mulVec_mulVec,
    mul_nonsing_inv _ (det_isUnit h.det_ne),one_mulVec]

theorem Coordinates.integral (h : X.Coordinates v B D w p) (x : Fin n → ℤ) :
    coordinatesOf B v (realVec x) = realVec (B *ᵥ x - w) := by
  rw [coordinatesOf,mulVec_sub,h.origin,← realVec_mulVec]
  ext; simp

theorem Coordinates.at_position (h : X.Coordinates v B D w p) (z : Fin n → ℝ)
    (i : X.Tight v) : (realMat D *ᵥ z) i =
      if X.slack v i.val = 0 then X.slack (pointAt B v z) i.val
      else 1 - X.slack (pointAt B v z) i.val := by
  simpa only [h.coordinates_at] using h.position (pointAt B v z) i

theorem Coordinates.vertex_feasible (h : X.Coordinates v B D w p)
    (ht : ChartTest B v w p H) (hv : X.Feasible v)
    {x : Fin n → ℤ} (hx : X.Feasible (realVec x)) :
    (X.vertexLabel v D w H p).Feasible (B *ᵥ x - w) := by
  have he := h.at_coordinates (realVec x)
  rw [h.integral] at he
  have hb := h.bounds hx
  rw [h.integral,← realVec_mulVec] at hb
  have hn (i) : 0 ≤ (D *ᵥ (B *ᵥ x - w)) i := by
    exact_mod_cast (show (0:ℝ) ≤ ((D *ᵥ (B *ᵥ x - w)) i : ℝ) from hb.1 i)
  have hu (i) : (D *ᵥ (B *ᵥ x - w)) i ≤ 1 := by
    exact_mod_cast (show ((D *ᵥ (B *ᵥ x - w)) i : ℝ) ≤ 1 from hb.2 i)
  refine ⟨hn,hu,?_,(ht.test _).mp ⟨x,he.symm⟩⟩
  intro i hi
  have e := h.at_position (realVec (B *ᵥ x - w)) i
  rw [← realVec_mulVec,realVec_apply,he,ite_eq_left (hv.2 _ hi),hx.2 _ hi] at e
  exact Int.cast_eq_zero.mp e

theorem Coordinates.box_point (h : X.Coordinates v B D w p) (hv : X.Feasible v)
    {z : Fin n → ℝ} (hb : ∀ i, 0 ≤ (realMat D *ᵥ z) i ∧ (realMat D *ᵥ z) i ≤ 1)
    (hf : ∀ i ∈ X.fixedAt v, (realMat D *ᵥ z) i = 0)
    (hl : ∀ i : X.Loose v, 0 ≤ X.slack (pointAt B v z) i.val ∧
      X.slack (pointAt B v z) i.val ≤ 1) :
    X.Feasible (pointAt B v z) := by
  constructor
  · intro i
    by_cases hi : X.slack v i = 0 ∨ X.slack v i = 1
    · have ha := hb ⟨i,hi⟩
      rw [h.at_position] at ha
      split at ha
      · exact ha
      · constructor <;> linarith
    · exact hl ⟨i,by push Not at hi; constructor <;> rcases hv.1 i with ⟨_,_⟩ <;> grind⟩
  · intro i hi
    let j : X.Tight v := ⟨i,.inl (hv.2 i hi)⟩
    have he := hf j hi
    rw [h.at_position,ite_eq_left (hv.2 i hi)] at he
    exact he

theorem Coordinates.of_vertex_label (h : X.Coordinates v B D w p)
    (hv : X.Feasible v) (hy : (X.vertexLabel v D w H p).Feasible y)
    (hl : ∀ i : X.Loose v, 0 ≤ X.slack (pointAt B v (realVec y)) i.val ∧
      X.slack (pointAt B v (realVec y)) i.val ≤ 1) :
    X.Feasible (pointAt B v (realVec y)) := by
  apply h.box_point hv _ _ hl
  · intro i
    rw [← realVec_mulVec,realVec_apply]
    exact_mod_cast (show 0 ≤ (D *ᵥ y) i ∧ (D *ᵥ y) i ≤ 1 from ⟨hy.lower i,hy.upper i⟩)
  · intro i hi
    rw [← realVec_mulVec,realVec_apply]
    exact_mod_cast (show (D *ᵥ y) i = 0 from hy.vanish i hi)

end GroupOptimization.TrimodularIP.UnitBox

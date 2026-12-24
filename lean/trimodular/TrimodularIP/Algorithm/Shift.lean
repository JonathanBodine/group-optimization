import TrimodularIP.Algorithm.AllTight

/-!
# First third of an odd ray at denominator two

The full change on each loose row is bounded by 3/2, and the shifted
point meets every row bound. If the full step fails, an originally
loose row becomes tight with nonzero slope.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H r : Fin n → ℤ}

def stepVector (B : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ℤ) :=
  (realMat B)⁻¹ *ᵥ realVec r

def thirdShift (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) (r : Fin n → ℤ) :=
  pointAt B v ((1/3:ℝ) • realVec r)

omit [Fintype ι] in
theorem shift_slack (X : UnitBox ι n) (v) (B : Matrix (Fin n) (Fin n) ℤ) (r) (i) :
    X.slack (thirdShift B v r) i =
    X.slack v i + (1/3:ℝ) * (realMat X.Q *ᵥ stepVector B r) i := by
  rw [thirdShift,pointAt,mulVec_smul,slack_step]
  rfl

omit [Fintype ι] in
theorem point_slack (X : UnitBox ι n) (v) (B : Matrix (Fin n) (Fin n) ℤ) (r) (i) :
    X.slack (pointAt B v (realVec r)) i =
    X.slack v i + (realMat X.Q *ᵥ stepVector B r) i := by
  simpa [pointAt,stepVector] using X.slack_step v (stepVector B r) i 1

omit [Fintype ι] in
theorem slack_multiple {a : ℤ} (h : IntegralPoint ((a:ℝ) • v)) (i : ι) :
    ∃ k : ℤ, (a:ℝ) * X.slack v i = k := by
  obtain ⟨x,hx⟩ := h
  refine ⟨a * X.a i + (X.Q *ᵥ x) i,?_⟩
  rw [Int.cast_add,Int.cast_mul]
  change _ = _ + realVec (X.Q *ᵥ x) i
  rw [realVec_mulVec,hx,mulVec_smul,Pi.smul_apply,smul_eq_mul,slack,mul_add]

theorem Coordinates.loose_half (h : X.Coordinates v B D w 2) (i : X.Loose v) :
    X.slack v i.val = 1/2 := by
  obtain ⟨k,hk⟩ := slack_multiple (X := X) h.denom.2.1 i.val
  norm_num at hk
  have h1 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith [i.property.1])
  have h2 : k < 2 := by exact_mod_cast (show (k:ℝ) < 2 by linarith [i.property.2])
  rw [show k = 1 by omega,Int.cast_one] at hk
  linarith

theorem Coordinates.loose_change (h : X.Coordinates v B D w 2)
    (hr : PositionRay D r) (i : X.Loose v) :
    |(realMat X.Q *ᵥ stepVector B r) i.val| ≤ 3/2 := by
  obtain ⟨H,he,_,hh⟩ := h.looseTest i 1 (by simp)
  have hb : |((H ⬝ᵥ r : ℤ) : ℝ)| ≤ 3 := by exact_mod_cast hh r hr.1
  rw [cast_dot_chart,he,smul_dotProduct,smul_eq_mul] at hb
  rw [stepVector,mulVec_mulVec]
  change |(realMat X.Q * (realMat B)⁻¹) i.val ⬝ᵥ realVec r| ≤ _
  rw [abs_mul] at hb
  norm_num at hb
  linarith

theorem Coordinates.third_feasible (h : X.Coordinates v B D w 2) (hv : X.Feasible v)
    (hr : PositionRay D r) (hy : (X.vertexLabel v D w H 2).Feasible r) :
    X.Feasible (thirdShift B v r) := by
  apply h.box_point hv
  · intro i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply]
    rcases hr.binary h.tu i with e|e <;> rw [e] <;> norm_num
  · intro i hi
    have he : (D *ᵥ r) i = 0 := hy.vanish _ hi
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply,he]
    norm_num
  · intro i
    change 0 ≤ X.slack (thirdShift B v r) i.val ∧ X.slack (thirdShift B v r) i.val ≤ 1
    rw [shift_slack,h.loose_half i]
    constructor <;> linarith [abs_le.mp (h.loose_change hr i)]

/-- Failure of the full step forces an endpoint at the shifted point.
The full step has integral slacks even though one of them is out of range. -/
theorem Coordinates.new_tight (h : X.Coordinates v B D w 2)
    (ht : ChartTest B v w 2 H) (hv : X.Feasible v)
    (hr : PositionRay D r) (hy : (X.vertexLabel v D w H 2).Feasible r)
    (hf : ¬X.Feasible (pointAt B v (realVec r))) :
    ∃ i : X.Loose v, (X.slack (thirdShift B v r) i.val = 0 ∨
      X.slack (thirdShift B v r) i.val = 1) ∧ (realMat X.Q *ᵥ stepVector B r) i.val ≠ 0 := by
  obtain ⟨x,hx⟩ : IntegralPoint (pointAt B v (realVec r)) := (ht.test r).mpr hy.residue
  have hm := mt (h.of_vertex_label hv hy) hf
  push Not at hm
  obtain ⟨i,hi⟩ := hm
  obtain ⟨k,hk⟩ := slack_multiple (X := X) (a := 1)
    (v := pointAt B v (realVec r)) ⟨x,by simpa using hx⟩ i.val
  rw [Int.cast_one,one_mul] at hk
  have he : k ≤ -1 ∨ 2 ≤ k := by
    by_contra! hn
    have h0 : (0:ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
    have h1 : (k:ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    exact (hi (hk.trans_ge h0)).not_ge (hk.trans_le h1)
  rw [point_slack,h.loose_half i] at hk
  refine ⟨i,?_⟩
  rw [shift_slack,h.loose_half i]
  have ha := abs_le.mp (h.loose_change hr i)
  rcases he with he|he
  · have hb : (k:ℝ) ≤ -1 := by exact_mod_cast he
    exact ⟨.inl (by linarith),by linarith⟩
  · have hb : (2:ℝ) ≤ k := by exact_mod_cast he
    exact ⟨.inr (by linarith),by linarith⟩

end GroupOptimization.TrimodularIP.UnitBox

import TrimodularIP.Algorithm.Shift
import TrimodularIP.Algorithm.Thirds

/-!
# Extremality and denominator at the one-third step (Lemma 3.5)

A symmetric feasible displacement annihilates every tight row of the
new point. The unchanged rows force it into the line of the original
circuit. A newly tight row then kills its sole scalar coefficient.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {v d : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H r : Fin n → ℤ}

omit [Fintype ι] in
theorem symmetric_zero (hp : X.Feasible (v+d)) (hn : X.Feasible (v-d)) (i : X.Tight v) :
    (realMat X.Q *ᵥ d) i.val = 0 := by
  have h1 := hp.1 i.val
  have h2 := hn.1 i.val
  rcases i.property with he|he <;>
    simp only [slack,mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply] at h1 h2 he <;>
    linarith

theorem Coordinates.shift_value (h : X.Coordinates v B D w 2)
    (r : Fin n → ℤ) (i : X.Tight v) :
    (1/3:ℝ) * ((D *ᵥ r) i : ℝ) =
      if X.slack v i.val = 0 then X.slack (thirdShift B v r) i.val
      else 1 - X.slack (thirdShift B v r) i.val := by
  have he := h.at_position ((1/3:ℝ) • realVec r) i
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply] at he
  exact he

theorem Coordinates.unchanged (h : X.Coordinates v B D w 2)
    (i : X.Tight v) (hi : (D *ᵥ r) i = 0) :
    X.slack (thirdShift B v r) i.val = X.slack v i.val := by
  have he := h.shift_value r i
  rcases i.property with hz|hz <;> rw [hi,hz] at he <;> rw [hz] <;> norm_num at he <;> linarith

theorem Coordinates.shift_line (h : X.Coordinates v B D w 2)
    (hr : PositionRay D r)
    (hp : X.Feasible (thirdShift B v r + d)) (hn : X.Feasible (thirdShift B v r - d)) :
    ∃ a : ℝ, d = a • stepVector B r := by
  have sub : support (realMat D *ᵥ (realMat B *ᵥ d)) ⊆ support (realVec (D *ᵥ r)) := by
    intro i hi
    by_contra hz
    have h0 : (D *ᵥ r) i = 0 := by
      have : realVec (D *ᵥ r) i = 0 := notMem_support.mp hz
      simpa using this
    have he := h.unchanged i h0
    let j : X.Tight (thirdShift B v r) := ⟨i.val,by rw [he]; exact i.property⟩
    have hq : (realMat X.Q *ᵥ d) i.val = 0 := symmetric_zero hp hn j
    apply hi
    rw [h.positions,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (det_isUnit h.det_ne),Matrix.mul_one]
    change realMat (X.tightMatrix v) i ⬝ᵥ d = _
    rw [tight_sign]
    split
    · exact hq
    · rw [neg_dotProduct]
      exact neg_eq_zero.mpr hq
  obtain ⟨a,ha⟩ := hr.1.elementary.line
    (y := realMat D *ᵥ (realMat B *ᵥ d)) ⟨_,rfl⟩ sub
  rw [realVec_mulVec,← mulVec_smul] at ha
  have hb := (h.identity.empty h.tu).injective ha
  refine ⟨a,?_⟩
  have he := congrArg ((realMat B)⁻¹).mulVec hb
  rw [mulVec_mulVec,nonsing_inv_mul _ (det_isUnit h.det_ne),one_mulVec,mulVec_smul] at he
  exact he

theorem Coordinates.third_vertex (h : X.Coordinates v B D w 2)
    (ht : ChartTest B v w 2 H) (hv : X.Feasible v)
    (hr : PositionRay D r) (hy : (X.vertexLabel v D w H 2).Feasible r)
    (hf : ¬X.Feasible (pointAt B v (realVec r))) :
    X.Vertex (thirdShift B v r) := by
  refine ⟨h.third_feasible hv hr hy,fun d hp hn ↦ ?_⟩
  obtain ⟨i,hi,hne⟩ := h.new_tight ht hv hr hy hf
  have hz : (realMat X.Q *ᵥ d) i.val = 0 := symmetric_zero hp hn ⟨i.val,hi⟩
  obtain ⟨a,rfl⟩ := h.shift_line hr hp hn
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right hne,zero_smul]

theorem Coordinates.shift_thirds (h : X.Coordinates v B D w 2) (hr : PositionRay D r) :
    ∃ i : X.Loose (thirdShift B v r),
      X.slack (thirdShift B v r) i.val = 1/3 ∨ X.slack (thirdShift B v r) i.val = 2/3 := by
  obtain ⟨i,hne⟩ := exists_coord hr.1.elementary.ne
  have h1 : (D *ᵥ r) i = 1 := (hr.binary h.tu i).resolve_left (by simpa using hne)
  have e := h.shift_value r i
  rw [h1,Int.cast_one,mul_one] at e
  split at e
  · exact ⟨⟨i.val,by constructor <;> linarith⟩,Or.inl e.symm⟩
  · have hs : X.slack (thirdShift B v r) i.val = 2 / 3 := by linarith
    exact ⟨⟨i.val,by constructor <;> linarith⟩,Or.inr hs⟩

omit [Fintype ι] in
theorem not_integral_of_loose (i : X.Loose v) : ¬ IntegralPoint v := by
  rintro ⟨x,hx⟩
  obtain ⟨k,hk⟩ := slack_multiple (X := X) (v := v) (a := 1) ⟨x,by simpa using hx⟩ i.val
  rw [Int.cast_one,one_mul] at hk
  have hi : 0 < k := by exact_mod_cast (i.property.1.trans_eq hk)
  have hj : k < 1 := by exact_mod_cast (hk.symm.trans_lt i.property.2)
  omega

/-- Any chart at the shifted vertex must have denominator three. -/
theorem Coordinates.shift_denominator (h : X.Coordinates v B D w 2) (hr : PositionRay D r)
    {C : Matrix (Fin n) (Fin n) ℤ}
    {E : Matrix (X.Tight (thirdShift B v r)) (Fin n) ℤ} {p : ℤ} {w' : Fin n → ℤ}
    (h' : X.Coordinates (thirdShift B v r) C E w' p) : p = 3 := by
  obtain ⟨i,hi⟩ := h.shift_thirds hr
  rcases h'.prime with rfl|e
  · have hg := h'.loose_half i
    rcases hi with hi|hi <;> linarith
  · exact e

end GroupOptimization.TrimodularIP.UnitBox

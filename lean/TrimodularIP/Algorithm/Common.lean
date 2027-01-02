import TrimodularIP.Algorithm.ShiftVertex

/-!
# Common rows and lost mass (Lemma 3.5, Case 2)

We retain an old tight row if its slack is unchanged. This definition
covers both the shift and the case of no change of vertex. The old
inward sign is used throughout, including for rows at upper bounds.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {u v x : Fin n → ℝ}
  {B C : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w r ℓ : Fin n → ℤ} {p : ℤ} {b : X.Tight u → ℝ}

/-- u is the original vertex and v is the denominator-three vertex. -/
def same (X : UnitBox ι n) (u v : Fin n → ℝ) (i : X.Tight u) :=
  X.slack v i.val = X.slack u i.val

def lostMass (X : UnitBox ι n) (u v : Fin n → ℝ) (b : X.Tight u → ℝ) :=
  ∑ i, if X.same u v i then 0 else b i

theorem lost_self (X : UnitBox ι n) (u) (b : X.Tight u → ℝ) : X.lostMass u u b = 0 := by
  simp [lostMass,same]

theorem Coordinates.lost_shift (h : X.Coordinates v B D w 2)
    (hr : PositionRay D r) (b : X.Tight v → ℝ) :
    X.lostMass v (thirdShift B v r) b = b ⬝ᵥ realVec (D *ᵥ r) := by
  apply sum_congr rfl
  intro i _
  rcases hr.binary h.tu i with he|he
  · have hh : X.same v (thirdShift B v r) i := h.unchanged i he
    simp [hh,he]
  · have hh : ¬ X.same v (thirdShift B v r) i := by
      intro hh
      have eq := h.shift_value r i
      unfold same at hh
      rw [he,Int.cast_one,mul_one,hh] at eq
      rcases i.property with hi|hi <;> norm_num [hi] at eq
    simp [hh,he]

def commonMap (X : UnitBox ι n) (u v : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℤ) :
    (Fin n → ℝ) →ₗ[ℝ] (X.Tight u → ℝ) :=
  let A := (realMat (X.tightMatrix u)).mulVecLin.comp ((realMat B)⁻¹).mulVecLin
  LinearMap.pi fun i ↦ if X.same u v i then (LinearMap.proj i).comp A else 0

omit [Fintype ι] in
theorem common_zero {i : X.Tight u} (hi : ¬ X.same u v i) :
    X.commonMap u v B x i = 0 := by
  simp [commonMap,hi]

omit [Fintype ι] in
theorem common_eq {i : X.Tight u} (hi : X.same u v i) :
    X.commonMap u v B x i = X.changeAt u ((realMat B)⁻¹ *ᵥ x) i := by
  simp [commonMap,hi,changeAt]

theorem Coordinates.common_position (h : X.Coordinates v B D w p)
    {i : X.Tight u} (hi : X.same u v i) (z : Fin n → ℝ) :
    ∃ j : X.Tight v, X.commonMap u v B z i = (realMat D *ᵥ z) j := by
  let j : X.Tight v := ⟨i.val,by rw [show X.slack v i.val = _ from hi]; exact i.property⟩
  have he : (realMat (X.tightMatrix v)) j = (realMat (X.tightMatrix u)) i := by
    rw [tight_sign,tight_sign]
    change (if X.slack v i.val = 0 then realMat X.Q i.val else -realMat X.Q i.val) = _
    rw [show X.slack v i.val = X.slack u i.val from hi]
  refine ⟨j,?_⟩
  rw [common_eq hi,h.positions,← mulVec_mulVec]
  exact congrArg (fun row ↦ row ⬝ᵥ ((realMat B)⁻¹ *ᵥ z)) he.symm

theorem Coordinates.common_nn (h : X.Coordinates v B D w p)
    (hz : 0 ≤ realMat D *ᵥ x) : 0 ≤ X.commonMap u v B x := by
  intro i
  by_cases hi : X.same u v i
  · obtain ⟨j,hj⟩ := h.common_position hi x
    rw [hj]
    exact hz j
  · rw [common_zero hi]; exact le_rfl

theorem Coordinates.common_integer (h : X.Coordinates v B D w p)
    (r : Fin n → ℤ) : ∃ a : X.Tight u → ℤ, X.commonMap u v B (realVec r) = realVec a := by
  have hh (i : X.Tight u) : ∃ k : ℤ, X.commonMap u v B (realVec r) i = k := by
    by_cases hi : X.same u v i
    · obtain ⟨j,hj⟩ := h.common_position hi (realVec r)
      rw [hj,← realVec_mulVec]
      exact ⟨_,rfl⟩
    · exact ⟨0,by rw [common_zero hi,Int.cast_zero]⟩
  choose a ha using hh
  exact ⟨a,funext ha⟩

theorem Coordinates.common_old (h : X.Coordinates v B D w p)
    {i : X.Tight u} (hi : X.same u v i) :
    X.commonMap u v B (coordinatesOf B v x) i = X.changeAt u (x-u) i := by
  rw [common_eq hi,coordinatesOf,mulVec_mulVec,nonsing_inv_mul _ (det_isUnit h.det_ne),
    one_mulVec]
  unfold same slack at hi
  rcases i.property with he|he
  · rw [changeAt_zero he,changeAt_zero he,mulVec_sub,mulVec_sub,Pi.sub_apply,Pi.sub_apply]
    linarith
  · rw [changeAt_one he,changeAt_one he,mulVec_sub,mulVec_sub,Pi.sub_apply,Pi.sub_apply]
    linarith

omit [Fintype ι] in
theorem old_bounds (hx : X.Feasible x) (i : X.Tight u) :
    0 ≤ X.changeAt u (x-u) i ∧ X.changeAt u (x-u) i ≤ 1 := by
  have hb := hx.1 i.val
  unfold slack at hb
  rcases i.property with he|he
  · rw [changeAt_zero he,mulVec_sub,Pi.sub_apply]
    unfold slack at he
    constructor <;> linarith
  · rw [changeAt_one he,mulVec_sub,Pi.sub_apply]
    unfold slack at he
    constructor <;> linarith

theorem OptimalPrices.common_bounds (hb : X.OptimalPrices u ℓ b)
    (h : X.Coordinates v B D w p) (hx : X.Feasible x) :
    b ⬝ᵥ X.commonMap u v B (coordinatesOf B v x) ≤ realVec ℓ ⬝ᵥ u - realVec ℓ ⬝ᵥ x ∧
    realVec ℓ ⬝ᵥ u - realVec ℓ ⬝ᵥ x ≤
      b ⬝ᵥ X.commonMap u v B (coordinatesOf B v x) + X.lostMass u v b := by
  rw [← hb.value x hx.2]
  constructor
  · apply dotProduct_le_dotProduct_of_nonneg_left _ hb.lower
    intro i
    by_cases hi : X.same u v i
    · exact (h.common_old hi).le
    · rw [common_zero hi]; exact (old_bounds hx i).1
  · rw [dotProduct,dotProduct,lostMass,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : X.same u v i
    · rw [ite_eq_left hi,add_zero,h.common_old hi]
    · rw [ite_eq_right hi,common_zero hi,mul_zero,zero_add]
      exact mul_le_of_le_one_right (hb.lower i) (old_bounds hx i).2

end GroupOptimization.TrimodularIP.UnitBox

import GeneralDeltaChallenges.HeightBound

/-! # Interpolation of a linear reading in a real box -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Gain

theorem interpolate : Interpolate := by
  intro n z l u a b c ha hb ac cb
  rcases ac.eq_or_lt with rfl|lt
  · exact ha
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  have pos : 0 < b-a := sub_pos.mpr (lt.trans_le cb)
  let t := (c-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ac) pos.le
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one pos).mpr (by linarith))
  refine ⟨(1-t) • x + t • y,?_,?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hx i).1 hs,mul_le_mul_of_nonneg_left (hy i).1 ht]
    linarith [mul_le_mul_of_nonneg_left (hx i).2 hs,mul_le_mul_of_nonneg_left (hy i).2 ht]
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,ex,ey,smul_eq_mul,smul_eq_mul]
  have eq : t*(b-a) = c-a := div_mul_cancel₀ _ pos.ne'
  linarith

end GroupOptimization.GeneralDeltaIP.Terrain

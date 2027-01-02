import TrimodularIP.Program

/-!
Signed register width from an absolute power-of-two bound.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open RationalTape
open scoped Classical



theorem integerSize {z : ℤ} {e : ℕ} (hz : z.natAbs ≤ 2 ^ e) :
    ratSize (z : ℚ) ≤ e + 3 := by
  have hs : z.natAbs.size ≤ e + 1 := Nat.size_le.mpr
    (hz.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self e)))
  have h₁ : Nat.size 1 = 1 := by decide
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast,h₁]
  omega

end GroupOptimization.TrimodularIP.Short.Translation

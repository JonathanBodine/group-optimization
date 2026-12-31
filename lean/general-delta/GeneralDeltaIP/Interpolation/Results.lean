import GeneralDeltaIP.Halving.Results
import GeneralDeltaIP.Batching.Results
import GeneralDeltaIP.Interpolation.Reduction

/-! # The explicit modulus of 72704d8a4393e060 -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem halving : Halving := halving_of_batching batching

theorem period_pos {a B : ℕ} (ha : 0 < a) (hB : 0 < B) (d : ℕ) :
    0 < period a B d :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hB)
    (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem interpolation : Interpolation := by
  intro N h r G _ _ T W γ B d hB _ _ split full
  let a := Fintype.card G
  let m := period a B d
  have hm : 0 < m := period_pos Fintype.card_pos hB d
  have hK : a * B * (a * B).factorial ∣ m :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply (halving T W γ B m hB split hK hm).interpolate full hm
  unfold m period
  rw [mul_assoc]
  exact dvd_mul_left _ _

end GroupOptimization.GeneralDeltaIP.Gain

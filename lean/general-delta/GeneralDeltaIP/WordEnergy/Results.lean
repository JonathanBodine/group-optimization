import GeneralDeltaIP.WordEnergy.Basic
import Mathlib.Tactic.Linarith

/-! # Choosing an exchange with two nonzero resulting gains

A transfer fails only at the two vectors `v` and `-w`. The candidates
for consecutive denominators are different and their sum is not
`v - w`, so they cannot both fail.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

private theorem avoid_zero {r : ℕ} {v w a b : Fin r → ℤ}
    (different : a ≠ b) (sum : a + b ≠ v - w) :
    (v - a ≠ 0 ∧ w + a ≠ 0) ∨ (v - b ≠ 0 ∧ w + b ≠ 0) := by
  have bad (t : Fin r → ℤ) (h : ¬ (v - t ≠ 0 ∧ w + t ≠ 0)) : t = v ∨ t = -w := by
    by_cases he : v - t = 0
    · exact Or.inl (sub_eq_zero.mp he).symm
    exact Or.inr (eq_neg_of_add_eq_zero_right (by_contra fun hn ↦ h ⟨he,hn⟩))
  by_contra h
  obtain ⟨ha,hb⟩ := not_or.mp h
  rcases bad a ha with rfl|rfl <;> rcases bad b hb with rfl|rfl
  · exact different rfl
  · exact sum (sub_eq_add_neg ..).symm
  · exact sum ((add_comm ..).trans (sub_eq_add_neg ..).symm)
  · exact different rfl

theorem exchange_fraction {r L Q : ℕ} (hL : 0 < L) (hQ : 2 < Q)
    {v w : Fin r → ℤ} (hne : v ≠ w)
    (cong : ∀ i, ((L * Q * (Q+1) : ℕ) : ℤ) ∣ v i - w i) :
    ∃ (J : ℕ) (p : Fin r → ℤ), Q ≤ J ∧ v - w = (J : ℤ) • ((L : ℤ) • p) ∧
      v - (L : ℤ) • p ≠ 0 ∧ w + (L : ℤ) • p ≠ 0 ∧
      energy (v - (L : ℤ) • p) + energy (w + (L : ℤ) • p) < energy v + energy w := by
  choose u hu using cong
  have he : v - w = ((L * Q * (Q+1) : ℕ) : ℤ) • u := funext hu
  have h : u ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (he.trans (smul_zero _)))
  let x := (L : ℤ) • u
  have hx : x ≠ 0 := smul_ne_zero (show (L : ℤ) ≠ 0 by omega) h
  have diff : v - w = ((Q : ℤ) * (Q+1)) • x := by
    unfold x
    rw [he,smul_smul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,
      mul_comm (L : ℤ)]
  have inj := smul_left_injective ℤ hx
  have different : ((Q : ℤ)+1) • x ≠ (Q : ℤ) • x :=
    fun e ↦ (show (Q : ℤ)+1 ≠ Q by omega) (inj e)
  have sum : ((Q : ℤ)+1) • x + (Q : ℤ) • x ≠ v - w := by
    rw [← add_smul,diff]
    intro e
    have hq : 2 < (Q : ℤ) := by omega
    have := inj e
    nlinarith
  rcases avoid_zero different sum with ⟨hv,hw⟩|⟨hv,hw⟩
  · have eq : v - w = (Q : ℤ) • (((Q : ℤ)+1) • x) := by rw [smul_smul,diff]
    refine ⟨Q,((Q : ℤ)+1) • u,le_rfl,?_⟩
    rw [smul_comm (L : ℤ) ((Q : ℤ)+1)]
    exact ⟨eq,hv,hw,energy_decrease (by omega) hne eq⟩
  · have eq : v - w = ((Q+1 : ℕ) : ℤ) • ((Q : ℤ) • x) := by
      rw [smul_smul,Nat.cast_add,Nat.cast_one,mul_comm,diff]
    refine ⟨Q+1,(Q : ℤ) • u,Nat.le_succ _,?_⟩
    rw [smul_comm (L : ℤ) (Q : ℤ)]
    exact ⟨eq,hv,hw,energy_decrease (by omega) hne eq⟩

end GroupOptimization.GeneralDeltaIP.Gain

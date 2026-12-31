import GeneralDeltaIP.Three.Cut

/-! # Quantitative reduction to three-connectivity -/

namespace GroupOptimization.GeneralDeltaIP.Three

open Binary Cap Saturation Module

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

theorem small (hc : Fintype.card ι < 4) : d₂ L ≤ 1 := by
  have := regularDistance_le_finrank (modTwo L)
  have := regularDistance_le_corank (modTwo L)
  unfold d₂
  omega

theorem power {d e b : ℕ} (h : d ≤ e) :
    2 ^ (d - 1) * (max 1 b + 1) ≤ 2 ^ (e - 1) * (max 1 b + 1) :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h 1))

private theorem merge {m n d e f b : ℕ} (hd : 1 < d) (he : e < d) (hf : f < d)
    (hm : m + 1 ≤ 2 ^ (e - 1) * (max 1 b + 1))
    (hn : n + 1 ≤ 2 ^ (f - 1) * (max 1 b + 1)) :
    m + n + 1 + 1 ≤ 2 ^ (d - 1) * (max 1 b + 1) := by
  have h₁ := hm.trans (power (e := d - 1) (by omega))
  have h₂ := hn.trans (power (e := d - 1) (by omega))
  rw [show d - 1 = d - 1 - 1 + 1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  omega

theorem estimate : Estimate := by
  intro ι _ L b hb
  induction ha : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    have base : max 1 b + 1 ≤ 2 ^ (rho L - 1) * (max 1 b + 1) := by
      simpa using (power (b := b) (d := 1) (e := rho L) (rho_pos L))
    by_cases hc : 4 ≤ Fintype.card ι
    · by_cases ht : ThreeConnected L
      · have := hb L .refl ht
        omega
      by_cases hd : 1 < rho L
      · rcases step ht hc hd with ⟨κ,hκ,M,hm,hn,hl⟩ |
          ⟨κ,η,hκ,hη,M,N,hm,hn,hk,hl,he,hf,hs⟩
        · have hm' := ih _ (hn.trans_eq ha) M (hb.minor hm) rfl
          have := hm'.trans (power hm.rho_le)
          omega
        · have hm' := ih _ (hk.trans_eq ha) M (hb.minor hm) rfl
          have hn' := ih _ (hl.trans_eq ha) N (hb.minor hn) rfl
          have := merge hd he hf hm' hn'
          omega
      have := d₂_eq_zero_of_cap_one (rho_le_iff.mp (le_of_not_gt hd))
      omega
    · have := small (L := L) (lt_of_not_ge hc)
      omega

end GroupOptimization.GeneralDeltaIP.Three

import GeneralDeltaIP.SmallDeletion.Scale

/-! # Deleting a bounded set from a sufficiently small lift

Choose an integer dilation k so that rescaling a unit box point gives
the requested upper bound. The initial lift is small enough that even
after dilation the entire deletion set has mass strictly below 1/d!.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

private theorem restricted_sum {N c d : ℕ} {S : Finset (Fin N)}
    (hs : S.card ≤ c) {v : Fin N → ℝ}
    (hv : ∀ i, v i ≤ 1 / (((c : ℝ) + 1) * d.factorial)) :
    ∑ i ∈ S, v i < 1 / (d.factorial : ℝ) := by
  have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hc : (S.card : ℝ) < (c : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hs
  calc
    _ ≤ ∑ _i ∈ S, 1 / (((c : ℝ) + 1) * d.factorial) := sum_le_sum fun i _ ↦ hv i
    _ = (S.card : ℝ) * (1 / (((c : ℝ) + 1) * d.factorial)) := by rw [sum_const,nsmul_eq_mul]
    _ < ((c : ℝ) + 1) * (1 / (((c : ℝ) + 1) * d.factorial)) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by field_simp

theorem smallDeletion_of_box (box : BasicBox) : SmallDeletion := by
  intro d c ε hε
  obtain ⟨k,large⟩ := exists_nat_gt (1 / ε)
  have hk := (one_div_pos.mpr hε).trans large
  have small : 1 / (k : ℝ) ≤ ε :=
    (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp large).le)
  let r := 1 / (((c : ℝ) + 1) * d.factorial)
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    refine (one_div_le_one_div_of_le zero_lt_one ?_).trans_eq one_div_one
    exact one_le_mul_of_one_le_of_one_le (by simp) hd
  refine ⟨r / k, div_pos hr hk,?_⟩
  intro J _ _ N A h F S hs x b hx hb he
  have upper (i) : (k : ℝ) * x i ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (hb i).2
  obtain ⟨y,hy,hc,ha,hu,gap⟩ :=
    box.scaled h F S x b k hx (fun i ↦ ⟨(hb i).1,(upper i).trans hr'⟩) he
  have total := hu.trans_lt (restricted_sum (d := d) hs upper)
  have deleted (i) (hi : i ∈ S) : y i = 0 := by
    by_contra hn
    exact total.not_ge ((gap i hn).trans (single_le_sum (fun j _ ↦ (hc j).1) hi))
  refine ⟨(1 / (k : ℝ)) • y,?_,?_,?_⟩
  · intro i hi
    have hz : y i = 0 := by
      by_cases hF : i ∈ F
      · exact deleted i (by_contra fun hs ↦ hi (mem_sdiff.mpr ⟨hF,hs⟩))
      exact hy i hF
    simp [hz]
  · intro i
    have pos := one_div_pos.mpr hk
    exact ⟨mul_nonneg pos.le (hc i).1,(mul_le_of_le_one_right pos.le (hc i).2).trans small⟩
  rw [mulVec_smul,ha,one_div,inv_smul_smul₀ hk.ne']

end GroupOptimization.GeneralDeltaIP.Gain

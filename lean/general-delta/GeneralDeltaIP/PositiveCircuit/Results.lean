import GeneralDeltaChallenges.PositivePacking
import GeneralDeltaIP.WordVertex.Results

/-!
# From positive kernel vectors to positive circuits

Scaling a nonzero vector by its largest coordinate pins a one while
rounding. A binary word of minimum support therefore has minimal support
even among real nonnegative kernel vectors. Replacing each packed word
by such a circuit can only reduce the load of each column.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}

theorem positive_subword (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x : Fin N → ℝ) (pos : ∀ i, 0 ≤ x i) (nz : x ≠ 0) (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ y ≠ 0 ∧
      ∀ i, x i = 0 → y i = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
  obtain ⟨i, _, top⟩ := univ.exists_max_image x ⟨j, mem_univ j⟩
  have hi : 0 < x i := (lt_of_le_of_ne (pos j) (Ne.symm hj)).trans_le (top j (mem_univ j))
  have box (k) : 0 ≤ ((x i)⁻¹ • x) k ∧ ((x i)⁻¹ • x) k ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr hi.le) (pos k),
      (inv_mul_le_iff₀ hi).mpr (by rw [mul_one]; exact top k (mem_univ k))⟩
  obtain ⟨y, bin, ker, _, pins⟩ := tu_word tu full ((x i)⁻¹ • x) 0 box
    (by rw [mulVec_smul, ht, smul_zero])
  refine ⟨y, bin, ker, ?_, fun k hk ↦ (pins k).1 (by simp [hk])⟩
  have one : y i = 1 := (pins i).2 (by simp [hi.ne'])
  exact fun e ↦ zero_ne_one ((congrFun e i).symm.trans one)

theorem positive_subcircuit (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) {x : Fin N → ℤ} (hx : PositiveWord T F x) :
    ∃ y, PositiveCircuit T F y ∧ y ≤ x := by
  classical
  have ex : ∃ n : ℕ, ∃ y, PositiveWord T F y ∧ y ≤ x ∧ (∑ i, (y i).toNat) = n :=
    ⟨_, x, hx, le_rfl, rfl⟩
  obtain ⟨y, hy, le, size⟩ := Nat.find_spec ex
  refine ⟨y, ⟨hy, ?_⟩, le⟩
  intro v pos nz ker sub i hi
  obtain ⟨z, bin, hz, hne, pins⟩ := positive_subword tu full v pos nz ker
  have zeros (k) (hk : y k = 0) : z k = 0 := pins k (sub k hk)
  have word : PositiveWord T F z :=
    ⟨fun k hk ↦ zeros k (hy.1 k hk), bin, hz, hne⟩
  have zy : z ≤ y := by
    intro k
    rcases hy.2.1 k with hk | hk
    · exact (zeros k hk).trans_le hk.ge
    · rw [hk]
      exact (bin k).elim (fun e ↦ e.trans_le zero_le_one) Eq.le
  by_contra hn
  have smaller : (∑ k, (z k).toNat) < ∑ k, (y k).toNat := by
    apply sum_lt_sum (fun k _ ↦ Int.toNat_le_toNat (zy k))
    refine ⟨i, mem_univ i, ?_⟩
    rw [pins i hi, (hy.2.1 i).resolve_left hn]
    decide
  exact smaller.not_ge (size.trans_le (Nat.find_min' ex ⟨z, word, zy.trans le, rfl⟩))

theorem packed_words (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (pack : Packed (PositiveCircuit T F) b) : Packed (PositiveWord T F) b := by
  intro ι _ f w words pos load
  choose g circuits le using fun j ↦ positive_subcircuit tu full (words j)
  apply pack g w circuits pos
  intro i
  refine le_trans (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pos j)) (load i)
  exact_mod_cast le j i

end GroupOptimization.GeneralDeltaIP.Gain

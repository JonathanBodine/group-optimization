import GeneralDeltaIP.CutEquivalence.Decompose

/-! # A bounded splitting yields a proper cut

Compare the sum of the gain multipliers with the prescribed content.
Uniqueness of the primitive direction puts every piece on the desired
ray. Any one piece then works, since its weight is below the content.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- The sign constraints on all summands bound each one in the signed box. -/
theorem CutEquivalence.piece_bounds {k : ℕ} {u : Fin N → ℤ} {v : Fin k → Fin N → ℤ}
    (hs : ∑ i, v i = u)
    (sign : ∀ i j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0)) (i : Fin k) (j : Fin N) :
    min 0 (u j) ≤ v i j ∧ v i j ≤ max 0 (u j) := by
  have total : ∑ t, v t j = u j := by
    simpa only [Finset.sum_apply] using congrFun hs j
  rcases le_total 0 (u j) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨(sign i j).1 h,(single_le_sum (fun t _ ↦ (sign t j).1 h) (mem_univ i)).trans_eq total⟩
  · rw [min_eq_right h,max_eq_left h]
    have hneg : -(v i j) ≤ ∑ t, -(v t j) :=
      single_le_sum (fun t _ ↦ neg_nonneg.mpr ((sign t j).2 h)) (mem_univ i)
    rw [sum_neg_distrib,total,neg_le_neg_iff] at hneg
    exact ⟨hneg,(sign i j).2 h⟩

theorem Splits.properCuts (split : Splits T W B) : ProperCuts T W B := by
  intro u p q n hu hp hg large
  have hn : 0 < n := by omega
  have ne : W *ᵥ u ≠ 0 := by
    intro he
    have e := congrArg (fun y ↦ q ⬝ᵥ y) (hg.symm.trans he)
    simp only [dotProduct_smul,hp,smul_eq_mul,mul_one,dotProduct_zero] at e
    omega
  obtain ⟨a,b,k,v,w,ha,hs,ok⟩ := split u hu ne
  have total : (n : ℤ) • p = ((∑ i, w i : ℕ) : ℤ) • a := by
    rw [← hg,← hs,mulVec_sum,Nat.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ ↦ (ok i).2.1
  obtain ⟨hw,rfl⟩ := primitive_gain_unique hn hp ha total
  have hk : 0 < k := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hw
    omega
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨ht,he,⟨hl,hr⟩,_⟩ := ok i
  exact ⟨v i,w i,hl,hr.trans_lt large,ht,he,
    CutEquivalence.piece_bounds hs (fun t ↦ (ok t).2.2.2) i⟩

theorem cutEquivalence : CutEquivalence := by
  intro N h r B T W _
  exact ⟨ProperCuts.splits,Splits.properCuts⟩

end GroupOptimization.GeneralDeltaIP.Gain

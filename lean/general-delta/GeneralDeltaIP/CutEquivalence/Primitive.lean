import GeneralDeltaChallenges.WordSplit

/-! # Content and primitive direction of an integral gain

Choose the least positive integral linear combination of the entries.
A nonzero remainder on division by this number would itself be a
smaller positive combination. The coefficients therefore give a
Bézout witness after dividing out the content.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {r : ℕ}

theorem primitive_gain (x : Fin r → ℤ) (hx : x ≠ 0) :
    ∃ (p q : Fin r → ℤ) (n : ℕ), 0 < n ∧ q ⬝ᵥ p = 1 ∧ x = (n : ℤ) • p := by
  classical
  have pos : ∃ n : ℕ, 0 < n ∧ ∃ q : Fin r → ℤ, q ⬝ᵥ x = (n : ℤ) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    rcases lt_or_gt_of_ne hi with h|h
    · refine ⟨(-x i).toNat,by omega,-Pi.single i 1,?_⟩
      rw [neg_dotProduct,single_dotProduct,one_mul,Int.toNat_of_nonneg (by omega)]
    · refine ⟨(x i).toNat,by omega,Pi.single i 1,?_⟩
      rw [single_dotProduct,one_mul,Int.toNat_of_nonneg h.le]
  let n := Nat.find pos
  obtain ⟨hn,q,hq⟩ := Nat.find_spec pos
  change q ⬝ᵥ x = (n : ℤ) at hq
  have hp : 0 < (n : ℤ) := by exact_mod_cast hn
  have divides (i) : (n : ℤ) ∣ x i := by
    apply Int.dvd_of_emod_eq_zero
    have hlo := Int.emod_nonneg (x i) hp.ne'
    have hhi := Int.emod_lt_of_pos (x i) hp
    by_contra h
    apply Nat.find_min pos (m := (x i % (n : ℤ)).toNat) (show _ < n by omega)
    refine ⟨by omega,Pi.single i 1 - (x i / (n : ℤ)) • q,?_⟩
    rw [sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,hq,smul_eq_mul,
      Int.toNat_of_nonneg hlo,Int.emod_def,mul_comm]
  choose p he using divides
  have e : x = (n : ℤ) • p := funext he
  refine ⟨p,q,n,hn,?_,e⟩
  rw [e,dotProduct_smul,smul_eq_mul] at hq
  exact mul_left_cancel₀ hp.ne' (hq.trans (mul_one _).symm)

private theorem content_dvd {p q v : Fin r → ℤ} {m n : ℕ}
    (h : q ⬝ᵥ p = 1) (e : (n : ℤ) • p = (m : ℤ) • v) : m ∣ n := by
  have d := congrArg (fun y ↦ q ⬝ᵥ y) e
  simp only [dotProduct_smul,smul_eq_mul,h,mul_one] at d
  exact Int.natCast_dvd_natCast.mp ⟨_,d⟩

/-- A nonzero gain has a unique positive multiple and primitive direction. -/
theorem primitive_gain_unique {p q v w : Fin r → ℤ} {m n : ℕ}
    (hn : 0 < n) (hp : q ⬝ᵥ p = 1) (hv : w ⬝ᵥ v = 1)
    (e : (n : ℤ) • p = (m : ℤ) • v) : n = m ∧ p = v := by
  have he := Nat.dvd_antisymm (content_dvd hv e.symm) (content_dvd hp e)
  subst m
  exact ⟨rfl,smul_right_injective _ (show (n : ℤ) ≠ 0 by omega) e⟩

end GroupOptimization.GeneralDeltaIP.Gain

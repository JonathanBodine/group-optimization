import GeneralDeltaChallenges.Marked
import GeneralDeltaIP.CutEquivalence.Primitive
import GeneralDeltaIP.ClosedGrid.Sites

/-!
# A primitive null direction from a narrow residue hull

Take a multiple `M` of the original modulus larger than the width threshold.
The value of a narrow row on a word of gain divisible by `M` must vanish.
Removing the content preserves vanishing and gives a row that is nonzero
modulo every prime.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r Q M : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {K : ℝ} {a : Fin r → ℤ}

private theorem dot_divisible {m : ℤ} (u : Fin r → ℤ) {v : Fin r → ℤ}
    (hv : ∀ i, m ∣ v i) : m ∣ u ⬝ᵥ v :=
  dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hv i) _

/-- Comparing a site with zero in both orders bounds the absolute value. -/
private theorem narrow_null (hQ : Q ∣ M) (hM : K < (M : ℝ))
    (small : ∀ v ∈ sites T W univ Q, ∀ w ∈ sites T W univ Q,
      realGain a ⬝ᵥ (v - w) < K) :
    NullValue T W (a ᵥ* W) M := by
  intro x bx tx hx
  have site : realGain (W *ᵥ x) ∈ sites T W univ Q := by
    choose y hy using fun i ↦ (Int.natCast_dvd_natCast.mpr hQ).trans (hx i)
    have eq : W *ᵥ x = (Q : ℤ) • y := funext hy
    exact ⟨y, ⟨x, fun i hi ↦ by simp at hi, bx, tx, eq⟩, congrArg realGain eq⟩
  have zero := zero_site T W univ Q
  have upper := small _ site _ zero
  have lower := small _ zero _ site
  rw [sub_zero] at upper
  rw [zero_sub, dotProduct_neg] at lower
  have bound : |realGain a ⬝ᵥ realGain (W *ᵥ x)| < (M : ℝ) :=
    (abs_lt.mpr ⟨neg_lt.mp lower, upper⟩).trans hM
  have cast : realGain a ⬝ᵥ realGain (W *ᵥ x) = ((a ⬝ᵥ W *ᵥ x : ℤ) : ℝ) := by
    simp [realGain, dotProduct]
  rw [cast, ← Int.cast_abs] at bound
  rw [← dotProduct_mulVec]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dot_divisible a hx)
  rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
  exact_mod_cast bound

theorem nullDirection : NullDirection := by
  intro Q hQ K hK
  obtain ⟨m, hm⟩ := exists_nat_gt K
  have large : K < ((Q * m : ℕ) : ℝ) :=
    hm.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left m hQ)
  refine ⟨Q * m, Nat.cast_pos.mp (hK.trans large), ?_⟩
  intro N h r T W narrow p hp
  unfold Wide at narrow
  push Not at narrow
  obtain ⟨b, hb, small⟩ := narrow
  have vanish := narrow_null (dvd_mul_right Q m) large small
  obtain ⟨a, q, n, hn, dual, eq⟩ := primitive_gain b hb
  refine ⟨a, ?_, ?_⟩
  · by_contra! h
    have d := dot_divisible q h
    rw [dual] at d
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using d))
  · intro x bx tx hx
    have e := vanish x bx tx hx
    rw [← dotProduct_mulVec, eq, smul_dotProduct, smul_eq_mul, dotProduct_mulVec] at e
    exact (mul_eq_zero.mp e).resolve_left (by omega)

end GroupOptimization.GeneralDeltaIP.Gain

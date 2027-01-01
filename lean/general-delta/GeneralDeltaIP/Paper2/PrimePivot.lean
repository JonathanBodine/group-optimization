import GeneralDeltaIP.Paper2.PrimeReduce
import GeneralDeltaIP.OddProgress.Results
import GroupOptimization.LP.Determinant
import GroupOptimization.Minimization.Vectors

/-! # Prime pivots, their binary test, and the bit bound on the number of steps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

open Finset Matrix Module Cap Saturation GroupConstrainedIP GroupSFM GroupSFM.Machine
open OddPivot Function
open scoped Classical

variable {r n p : ℕ}
variable {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}

def fuel (H : Matrix (Fin r) (Fin n) ℤ) := (r + (Value.integerMatrix H).width) * r

theorem magnitude_bound (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    magnitude H I ≤ 2 ^ fuel H := by
  let b := (Value.integerMatrix H).width
  have h (i j) : ((H.submatrix id I) i j).natAbs ≤ 2 ^ b := by
    apply le_of_lt
    apply Nat.size_le.mp
    have hw := Value.mat_entry (overQ H) i (I j)
    change RationalTape.ratSize ((H i (I j) : ℤ) : ℚ) ≤ b at hw
    simp only [RationalTape.ratSize, Rat.num_intCast, Rat.den_intCast] at hw
    change (H i (I j)).natAbs.size ≤ b
    omega
  refine (LP.det_power_bound _ h).trans ?_
  rw [fuel, pow_mul, pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self) _

theorem raw_ne_zero : valid H I ↔ magnitude H I ≠ 0 := by
  rw [OddPivot.valid_iff, normalized_ne_zero_iff]

theorem raw_ratio (v : valid H I) (i : Fin r) (j : Fin n) :
    magnitude H I * (chart H I i j).num.natAbs =
    magnitude H (update I i j) * (chart H I i j).den := by
  rw [← content_mul_normalized, ← content_mul_normalized H (update I i j),
    mul_assoc, mul_assoc, (ratio H I v).2 i j]

theorem bound (hp : p.Prime) (v : valid H I) :
    (magnitude H I).factorization p ≤ fuel H := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  refine (Nat.pow_le_pow_left hp.two_le _).trans ?_
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (raw_ne_zero.mp v))
    (Nat.ordProj_dvd _ _)).trans (magnitude_bound H I)

theorem valuation_drop (hp : p.Prime) {a b : ℕ} {q : ℚ} (ha : a ≠ 0) (hq : p ∣ q.den)
    (eq : a * q.num.natAbs = b * q.den) :
    b ≠ 0 ∧ b.factorization p < a.factorization p := by
  have odd : ¬ p ∣ q.num.natAbs :=
    hp.coprime_iff_not_dvd.mp (q.reduced.of_dvd_right hq).symm
  have hn : q.num.natAbs ≠ 0 := fun h ↦ odd (h.symm ▸ dvd_zero p)
  have hb : b ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero ha hn : b * q.den ≠ 0)
  have val := congrArg (fun x : ℕ ↦ x.factorization p) eq
  simp only [Nat.factorization_mul ha hn, Nat.factorization_mul hb q.den_ne_zero,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd odd, add_zero] at val
  exact ⟨hb, val.symm ▸ Nat.lt_add_of_pos_right
    (hp.factorization_pos_of_dvd q.den_ne_zero hq)⟩

theorem decrease (hp : p.Prime) (v : valid H I) {i : Fin r} {j : Fin n}
    (h : p ∣ (chart H I i j).den) :
    valid H (update I i j) ∧
    (magnitude H (update I i j)).factorization p < (magnitude H I).factorization p := by
  obtain ⟨nz,lt⟩ := valuation_drop hp (raw_ne_zero.mp v) h (raw_ratio v i j)
  exact ⟨raw_ne_zero.mpr nz,lt⟩

/-- Avoid inspecting the encoding of a computed rational. Test divisibility of
the old and adjacent determinants by the same powers of the input prime. -/
theorem test (hp : p.Prime) (v : valid H I) (i : Fin r) (j : Fin n) :
    p ∣ (chart H I i j).den ↔
    ∃ k : Fin (fuel H + 1), ((p ^ k.val : ℕ) : ℤ) ∣ (H.submatrix id I).det ∧
      ¬ ((p ^ k.val : ℕ) : ℤ) ∣ (H.submatrix id (update I i j)).det := by
  simp only [Int.natCast_dvd]
  constructor
  · intro h
    obtain ⟨nv,lt⟩ := decrease hp v h
    exact ⟨⟨_,Nat.lt_succ_of_le (bound hp v)⟩,Nat.ordProj_dvd _ _,
      fun h ↦ lt.not_ge ((hp.pow_dvd_iff_le_factorization (raw_ne_zero.mp nv)).mp h)⟩
  · rintro ⟨k,d,nd⟩
    by_contra h
    apply nd
    apply ((hp.coprime_iff_not_dvd.mpr h).pow_left k.val).dvd_of_dvd_mul_right
    change p ^ k.val ∣ magnitude H (update I i j) * (chart H I i j).den
    rw [← raw_ratio v i j]
    exact dvd_mul_of_dvd_left d _

end GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

import Mathlib.Data.Nat.Size
import OAI.Optimization.LinearProgramming.PriceGame.LearningExperts

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Learning
namespace Bits

open Finset

/-- The denominator common to all raw representatives in the manuscript (d₀ = 64). -/
def commonDenominator : ℕ := (Icc 1 66).lcm id

theorem commonDenominator_pos : 0 < commonDenominator := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hi).1

theorem representative_den_dvd {p : ℕ} (d : Paths.Costs (Fin (p+1))) (a i : Fin (p+1)) :
    (representative d a i).den ∣ p + 1 := by
  let z : ℤ := ∑ s, potential d a s i
  have he : representative d a i = Rat.divInt z (p+1 : ℕ) := by
    rw [Rat.divInt_eq_div]
    simp [representative, z]
  rw [he]
  exact_mod_cast Rat.den_dvd z (p+1 : ℕ)

private theorem num_eq_mul_den (q : ℚ) : (q.num : ℚ) = q * (q.den : ℚ) := by
  exact (div_eq_iff (show (q.den : ℚ) ≠ 0 by exact_mod_cast q.den_nz)).mp q.num_div_den

private theorem size_mul_le (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    x*y ≤ x*(2^y.size) := Nat.mul_le_mul_left _ (Nat.lt_size_self y).le
    _ < (2^x.size)*(2^y.size) := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self x) (by positivity)

/-- Bounds for the reduced fractions obtained from the actual list of experts. -/
theorem generated_fraction {p R : ℕ} {a : Fin (p+1)} {s : Experts.Feature (p+1) → Finset ℚ}
    {v : Fin (p+1) → ℚ} (hv : v ∈ Experts.generate R a s) (i : Fin (p+1)) :
    (v i).den ∣ p+1 ∧ (v i).num.natAbs ≤ (R+1)*(p+1) := by
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hv
  cases ht : cellTable R a (Experts.observations s c) with
  | none => simp [cellRepresentative, ht] at hc
  | some t =>
    have he : representative (Paths.read t) a = v := by simpa [cellRepresentative, ht] using hc
    have hd : (v i).den ∣ p+1 := he ▸ representative_den_dvd (Paths.read t) a i
    refine ⟨hd, ?_⟩
    have box := (Experts.generated_sound hv).2.1 i
    have hlow : 0 ≤ v i := by
      have hL : (0 : ℤ) ≤ boxLower a i := by simp [boxLower]; split <;> omega
      exact (by exact_mod_cast hL : (0 : ℚ) ≤ boxLower a i).trans box.1
    have hup : v i ≤ (R+1 : ℕ) := by
      have hU : boxUpper R a i ≤ (R+1 : ℕ) := by simp [boxUpper]; split <;> omega
      exact box.2.trans (by exact_mod_cast hU)
    have hden : (v i).den ≤ p+1 := Nat.le_of_dvd (by omega) hd
    have hnum0 : (0 : ℤ) ≤ (v i).num := by
      have h : (0 : ℚ) ≤ (v i).num := by rw [num_eq_mul_den]; positivity
      exact_mod_cast h
    have hnum : ((v i).num : ℚ) ≤ (R+1 : ℕ) * (p+1 : ℕ) := by
      rw [num_eq_mul_den]
      apply mul_le_mul hup (by exact_mod_cast hden) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hi : (v i).num ≤ ((R+1)*(p+1) : ℕ) := by exact_mod_cast hnum
    exact_mod_cast (show ((v i).num.natAbs : ℤ) ≤ ((R+1)*(p+1) : ℕ) by
      rw [Int.natCast_natAbs, abs_of_nonneg hnum0]; exact hi)

theorem generated_common_denominator {p R : ℕ} {a : Fin (p+1)}
    {s : Experts.Feature (p+1) → Finset ℚ} {v : Fin (p+1) → ℚ}
    (hv : v ∈ Experts.generate R a s) (hp : p ≤ 65) (i : Fin (p+1)) :
    (v i).den ∣ commonDenominator :=
  (generated_fraction hv i).1.trans (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

theorem generated_bit_lengths {p R : ℕ} {a : Fin (p+1)}
    {s : Experts.Feature (p+1) → Finset ℚ} {v : Fin (p+1) → ℚ}
    (hv : v ∈ Experts.generate R a s) (i : Fin (p+1)) :
    (v i).den.size ≤ (p+1).size ∧ (v i).num.natAbs.size ≤ (R+1).size + (p+1).size := by
  obtain ⟨hd, hn⟩ := generated_fraction hv i
  exact ⟨Nat.size_le_size (Nat.le_of_dvd (by omega) hd), (Nat.size_le_size hn).trans (size_mul_le _ _)⟩

end Bits
end Learning
end PriceGame
end LinearProgramming
end Optimization
end OAI

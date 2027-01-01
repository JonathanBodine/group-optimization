import GeneralDeltaIP.Paper6.ShoreDouble

/-! # A diameter bound depending on the original edge count alone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Moves OAI.Optimization.LinearProgramming.Lattice

variable {n m : ℕ}

def width (m : ℕ) := 32*(m+1)^3
def blocks (m : ℕ) := 4*m + width m
def rounds (m : ℕ) := (8*m+1) * blocks m

theorem lpCount (m : ℕ) : rounds m + 1 ≤ 1024*(m+1)^5 := by
  unfold rounds blocks width
  ring_nf
  omega

theorem short (c : Fin m → ℤ) :
    (2 * (Gain.norm (Pricing.weights c)).natAbs).size ≤ width m := by
  refine (Gain.FiberCost.diameter _ (Pricing.weights_spec c).1).trans ?_
  unfold width radixWidth precisionExponent
  have t := Nat.size_le_self (m+1)
  calc
    _ ≤ 2*m + ((m+1)+(4*(m+1)+(m+1)+6)*(m+1)+3)*m := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem priceLimit (c : Fin m → ℤ) (d : Fin n → ℤ)
    (j : Fin (edges n m).n) : |pack (weights d (Pricing.weights c)) j| ≤ (2:ℤ)^width m := by
  have hn := Gain.norm_nonneg (Pricing.weights c)
  have hw : 2 * Gain.norm (Pricing.weights c) < (2:ℤ)^width m := by
    have h := Nat.size_le.mp (short c)
    have v : ((2 * (Gain.norm (Pricing.weights c)).natAbs : ℕ) : ℤ) < (2:ℤ)^width m := by
      exact_mod_cast h
    simpa [abs_of_nonneg hn] using v
  unfold pack
  generalize (edges n m).e j = e
  rcases e with i|i|u
  · have hi : |Pricing.weights c i| ≤ Gain.norm (Pricing.weights c) :=
      single_le_sum (f := fun j ↦ |Pricing.weights c j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    change |Pricing.weights c i| ≤ _
    omega
  · simp [weights]
  change |toll d (Pricing.weights c) u| ≤ _
  unfold toll fee
  split <;> rw [abs_le] <;> omega

theorem diameter (J : Job) {x : Fin J.reduce.N → ℤ} (hx : good J.reduce.f x) :
    |J.reduce.c ⬝ᵥ x| < (2:ℤ)^blocks J.m := by
  calc
    _ ≤ ∑ j, |J.reduce.c j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (2:ℤ)^width J.m * x j := by
      refine sum_le_sum fun j _ ↦ ?_
      rcases hx.1 j with h|h
      · simp [h]
      rw [h,mul_one,mul_one]
      exact priceLimit J.c J.d j
    _ < _ := by
      rw [← mul_sum,blocks,pow_add,mul_comm ((2:ℤ)^(4*J.m))]
      refine mul_lt_mul_of_pos_left ((support (f := J.f) (d := J.d) hx).trans_lt ?_) (by positivity)
      exact_mod_cast Nat.lt_two_pow_self

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

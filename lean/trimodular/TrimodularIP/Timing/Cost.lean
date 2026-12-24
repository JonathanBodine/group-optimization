import TrimodularIP.Algorithm.Label
import TrimodularIP.Reduction.Working
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call

/-!
# Tie-breaking for the binary TU solver in Section 3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} (P : Label (Fin m) n) (c : Fractions m)

/-- We break ties by the weight of the entire binary vector, including forced zeros. -/
def scaled : Vec ℤ m := fun i ↦ ((m : ℤ) + 1) * clearVec c i + 1

def objective : Vec ℤ n := scaled c ᵥ* P.D

theorem objective_dot (y : Vec ℤ n) :
    P.objective c ⬝ᵥ y = ((m : ℤ) + 1) * (clearVec c ⬝ᵥ (P.D *ᵥ y)) + P.weight y := by
  rw [objective,← dotProduct_mulVec]
  simp only [weight,dotProduct,scaled,add_mul,one_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem weight_bounds {y : Vec ℤ n} (hy : P.Feasible y) :
    0 ≤ P.weight y ∧ P.weight y ≤ (m : ℤ) :=
  ⟨sum_nonneg fun i _ ↦ hy.lower i,
    (sum_le_sum (s := univ) fun i _ ↦ hy.upper i).trans (by simp)⟩

theorem lex_cost {y z : Vec ℤ n} (hy : P.Feasible y) (hz : P.Feasible z)
    (hc : P.objective c ⬝ᵥ y ≤ P.objective c ⬝ᵥ z) :
    (clearVec c ⬝ᵥ (P.D *ᵥ y) ≤ clearVec c ⬝ᵥ (P.D *ᵥ z)) ∧
    (clearVec c ⬝ᵥ (P.D *ᵥ y) = clearVec c ⬝ᵥ (P.D *ᵥ z) → P.weight y ≤ P.weight z) := by
  rw [objective_dot,objective_dot] at hc
  constructor
  · by_contra! h
    have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h)
      (show 0 ≤ (m : ℤ) + 1 by omega)
    linarith only [hc,hh,(P.weight_bounds hy).1,(P.weight_bounds hz).2]
  · intro h
    rw [h] at hc
    exact le_of_add_le_add_left hc

def prices : Fin m → ℝ := fun i ↦ (c.val i : ℝ)

theorem cleared_dot (v : Vec ℤ m) :
    (↑(clearVec c ⬝ᵥ v) : ℝ) = (factor c : ℝ) * (prices c ⬝ᵥ realVec v) := by
  simp only [dotProduct,Int.cast_sum,mul_sum,Int.cast_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have hv := congrFun (cleared c) i
  change (clearVec c i : ℚ) = (factor c : ℚ) * c.val i at hv
  have he : (clearVec c i : ℝ) = (factor c : ℝ) * prices c i := by
    unfold prices
    exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℝ)) hv
  rw [he,mul_assoc]
  rfl

theorem lex_real {y z : Vec ℤ n} (hy : P.Feasible y) (hz : P.Feasible z)
    (hc : P.objective c ⬝ᵥ y ≤ P.objective c ⬝ᵥ z) :
    prices c ⬝ᵥ realVec (P.D *ᵥ y) ≤ prices c ⬝ᵥ realVec (P.D *ᵥ z) ∧
    (prices c ⬝ᵥ realVec (P.D *ᵥ y) = prices c ⬝ᵥ realVec (P.D *ᵥ z) →
      P.weight y ≤ P.weight z) := by
  have hf : (0 : ℝ) < factor c := by exact_mod_cast Certificates.positive c
  obtain ⟨h1,h2⟩ := P.lex_cost c hy hz hc
  constructor
  · apply le_of_mul_le_mul_left _ hf
    rw [← cleared_dot,← cleared_dot]
    exact_mod_cast h1
  · intro h
    apply h2
    refine (Int.cast_injective (α := ℝ)) ?_
    rw [cleared_dot,cleared_dot,h]

end GroupOptimization.TrimodularIP.Label

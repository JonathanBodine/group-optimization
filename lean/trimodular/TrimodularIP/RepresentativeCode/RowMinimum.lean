import TrimodularIP.RepresentativeCode.Twice

/-! # Objective and correctness of the minimum row program -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Toolkit GroupConstrainedIP.Certificates

namespace Minimum

variable {C : Mat ℤ n m} {x h w : Fin n → ℤ} {M : ℤ}
    {P N : Finset (Fin n)} {y : Fin (n+n) → ℤ}


def score (x : Fin n → ℤ) := Fin.append (-x) (-x)

def icost (w x : Fin n → ℤ) := ∑ i, |w i| * x i

theorem real_cost (w x : Fin n → ℤ) : cost (realVec w) (realVec x) = (icost w x : ℝ) := by
  simp [cost,icost]

theorem score_eq (x : Fin n → ℤ) (y : Fin (n+n) → ℤ) :
    -(score x ⬝ᵥ y) = ∑ i, (y (i.castAdd n) + y (Fin.natAdd n i)) * x i := by
  simp only [score,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.neg_apply,
    neg_mul,sum_neg_distrib,neg_add,neg_neg,add_mul,sum_add_distrib]
  simp [mul_comm]

theorem sep_score (x w : Fin n → ℤ) : -(score x ⬝ᵥ separate w) = icost w x := by
  rw [score_eq,icost]
  apply sum_congr rfl
  intro i _
  simp only [separate,Fin.append_left,Fin.append_right]
  congr 1
  rw [abs_eq_max_neg]
  omega

theorem combined_score (hx : 0 ≤ x) (hy : 0 ≤ y) :
    icost (combine y) x ≤ -(score x ⬝ᵥ y) := by
  rw [score_eq]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hx i)
  have hl : 0 ≤ y (i.castAdd n) := hy _
  have hr : 0 ≤ y (Fin.natAdd n i) := hy _
  rw [combine,abs_le]
  omega

theorem feasible (ex : ∃ w, Fits C h P N M w) :
    (boundedActivities (K := ℚ) (twice C) (Cᵀ *ᵥ h) (Cᵀ *ᵥ h) 0 (caps P N M)).Nonempty :=
  ⟨_,box_int_iff.mpr (separate_mem ex.choose_spec)⟩

def solve (ht : C.IsTotallyUnimodular) (ex : ∃ w, Fits C h P N M w) (x : Fin n → ℤ) :=
  combine (optimum (twiceTU ht) (feasible ex) (score x))

theorem solve_spec (ht : C.IsTotallyUnimodular) (ex : ∃ w, Fits C h P N M w)
    (hm : 0 ≤ M) (hx : 0 ≤ x) :
    Fits C h P N M (solve ht ex x) ∧ ∀ w, Fits C h P N M w →
      cost (realVec (solve ht ex x)) (realVec x) ≤ cost (realVec w) (realVec x) := by
  have hy := optimum_spec (twiceTU ht) (feasible ex) (score x)
  refine ⟨combine_mem hm hy.1,fun w hw ↦ ?_⟩
  have hh := (combined_score hx hy.1.1).trans (neg_le_neg (hy.2 _ (separate_mem hw)))
  rw [sep_score] at hh
  rw [real_cost,real_cost]
  exact_mod_cast hh

theorem rep_iff :
    Cᵀ *ᵥ w = Cᵀ *ᵥ h ↔ ∀ v ∈ columns C, realVec w ⬝ᵥ v = realVec h ⬝ᵥ v := by
  rw [← sub_eq_zero,← mulVec_sub,← Toolkit.null_iff,← Sites.orth_columns_eq_null,
    show realVec (w-h) = realVec w - realVec h by ext; simp]
  change (∀ v ∈ columns C, (realVec w - realVec h) ⬝ᵥ v = 0) ↔ _
  simp only [sub_dotProduct,sub_eq_zero]

end Minimum

end GroupOptimization.TrimodularIP.RepresentativeCode

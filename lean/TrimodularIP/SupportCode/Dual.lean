import TrimodularIP.SupportCode.Masked

/-! # Multipliers of the masked box give a minimum-cost row -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {r : Vec ℤ m} {x : Vec ℚ m} {y : Vec ℝ n}
  {S U : Finset (Fin m)} {b : ℚ}

def combine (S : Finset (Fin m)) (f : Vec ℝ (m+m)) : Vec ℝ m :=
  fun i ↦ if i ∈ S then f (i.castAdd m) - f (Fin.natAdd m i) else 0

theorem combine_support (S : Finset (Fin m)) (f : Vec ℝ (m+m)) :
    support (combine S f) ⊆ (S : Set (Fin m)) := by
  intro i hi
  by_contra hn
  exact hi (by simp [combine,show i ∉ S from hn])

theorem combine_eval (S : Finset (Fin m)) (A : Mat ℤ m n) (f : Vec ℝ (m+m)) (y : Vec ℝ n) :
    combine S f ⬝ᵥ (realMat A *ᵥ y) = f ⬝ᵥ (realMat (system S A) *ᵥ y) := by
  rw [system_apply,dotProduct,dotProduct,Fin.sum_univ_add,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.append_left,Fin.append_right,Pi.neg_apply,keep_apply]
  by_cases hi : i ∈ S <;> simp [combine,hi,sub_eq_add_neg,add_mul]

theorem combine_cost (S : Finset (Fin m)) {f : Vec ℝ (m+m)} (hf : 0 ≤ f) (hx : 0 ≤ x) :
    cost (combine S f) (LP.toReal x) ≤ f ⬝ᵥ LP.toReal (bounds x) := by
  rw [cost,dotProduct,Fin.sum_univ_add,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h1 : 0 ≤ f (i.castAdd m) := hf _
  have h2 : 0 ≤ f (Fin.natAdd m i) := hf _
  have he : |combine S f i| ≤ f (i.castAdd m) + f (Fin.natAdd m i) := by
    rw [abs_le,combine]
    split <;> constructor <;> linarith
  have hp : 0 ≤ (x i : ℝ) := Rat.cast_nonneg.mpr (hx i)
  simpa only [bounds,LP.toReal,ratVec,Fin.append_left,Fin.append_right,add_mul] using mul_le_mul_of_nonneg_right he hp

theorem dual_row (hx : 0 ≤ x) {z : Vec ℚ (m+m)} (hz : 0 ≤ z)
    (he : (overQ (system S A))ᵀ *ᵥ z = target A r) :
    Admits A r x (bounds x ⬝ᵥ z) S := by
  have hpos : 0 ≤ LP.toReal z := by rw [← LP.real_zero,LP.cast_le]; exact hz
  refine ⟨_,combine_support S (LP.toReal z),?_,?_⟩
  · intro y
    have hd : (realMat (system S A))ᵀ *ᵥ LP.toReal z = LP.toReal (target A r) :=
      (LP.cast_mul (system S A)ᵀ z).trans (congrArg LP.toReal he)
    rw [combine_eval,← target_eq,← hd,mulVec_transpose,dotProduct_mulVec]
  rw [dotProduct_comm,← LP.cast_dot]
  exact combine_cost S hpos hx

end GroupOptimization.TrimodularIP.UnitBox.SupportCode

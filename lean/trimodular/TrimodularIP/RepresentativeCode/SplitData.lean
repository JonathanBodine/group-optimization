import TrimodularIP.RepresentativeCode.SlotsCode

/-! # Correctness of the two row minimizations around a switch batch -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Slots Minimum Sites Function

theorem image_columns (C : Mat ℤ n m) : image (overQ C) = columns C := by
  have h : extend (overQ C) = realMat C := by ext; simp [extend,overQ,realMat]
  unfold image
  rw [h]
  rfl

structure SplitData where
  n : ℕ
  m : ℕ
  p : ℕ
  C : Mat ℤ n m
  h : Fin n → ℤ
  x : Fin n → ℤ
  y : Fin n → ℝ
  z : Fin n → ℝ
  a : Fin n → ℝ
  b : Fin n → ℚ
  W : ℝ
  tu : C.IsTotallyUnimodular
  modulus : p = 2 ∨ p = 3
  bound : ∀ q, Circuits.Circuit (columns C) q → |h ⬝ᵥ q| ≤ 3
  member : realVec x ∈ columns C
  nn : 0 ≤ x
  split : SignedSplit (columns C) (realVec h) (realVec x) y z a (fun i ↦ (b i : ℝ))
  cover : Covers (columns C) p h (fun i ↦ (b i : ℝ)) 30
  budget : exteriorCost (fun i ↦ (b i : ℝ)) (realVec x) y z ≤ 30 * W

namespace SplitData
variable (P : SplitData)

def D := (support P.y ∪ support P.z).toFinset

def Result (g : Fin P.n → ℤ) :=
  (∀ v, realVec v ∈ columns P.C → g ⬝ᵥ v ≡ P.h ⬝ᵥ v [ZMOD P.p]) ∧
    cost (realVec g) (realVec P.x) ≤ 1170 * P.W

theorem member' : realVec P.x ∈ image (overQ P.C) := by rw [image_columns]; exact P.member

theorem nonneg : 0 ≤ P.b := fun i ↦ by simpa using P.split.b_nonneg i

theorem bound_price : charge P.b (realVec (hide P.D P.x)) ≤ 30 * P.W := by
  apply le_trans _ P.budget
  rw [← hide_realVec]
  apply le_of_eq
  change (fun i ↦ (P.b i : ℝ)) ⬝ᵥ hide P.D (realVec P.x) = _
  unfold exteriorCost dotProduct
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P.y i = 0 <;> by_cases hj : P.z i = 0 <;> simp [hide,D,hi,hj]

theorem data {r : Fin P.n → ℤ}
    (hr : Conforms (realVec r) P.a)
    (he : ∀ v ∈ columns P.C, realVec r ⬝ᵥ v = realVec P.h ⬝ᵥ v)
    (hb : ∀ i, |r i| ≤ 3) :
    ∃ t, ExpansionData (overQ P.C) P.D (rows P.D r) (Slots.active P.D r) P.p r P.h t ∧
      Covers (project (image (overQ P.C)) P.D) P.p t (fun i ↦ (P.b i : ℝ)) 18 := by
  have hp := P.modulus
  obtain ⟨_,k,_,hd,hc⟩ := exteriorDescent (UnitSpace.of_columns P.tu) (by omega : 0 < P.p)
    P.bound P.split P.cover
  have hD : (P.D : Set _) = support P.y ∪ support P.z := Set.coe_toFinset _
  refine ⟨k,?_,by rw [image_columns,hD]; exact hc⟩
  refine ⟨by rw [image_columns]; exact UnitSpace.of_columns P.tu,hp,rows_copy,
    by rw [image_columns];exact P.bound,by rw [image_columns,hD];exact hd,rows_pad,?_,?_⟩
  · refine ⟨P.y-P.z,by rw [image_columns];exact (columns P.C).sub_mem P.split.y_mem P.split.z_mem,
      ?_,rows_pos (fun i hi ↦ signedPositive P.split hr i (by rw [← hD];exact hi))⟩
    rw [hD]
    intro i hi
    by_contra h
    simp only [Set.mem_union,mem_support,not_or,not_not] at h
    exact hi (by simp [h.1,h.2])
  intro v hv
  rw [image_columns] at hv
  rw [rows_value hb]
  apply Int.cast_injective (α := ℝ)
  rw [← realVec_dot,← realVec_dot,he _ hv]

theorem bound_row {r : Fin P.n → ℤ}
    (hmin : cost (realVec r) (realVec (hide P.D P.x)) ≤ cost P.a (realVec (hide P.D P.x))) :
    cost (realVec r) (realVec (hide P.D P.x)) ≤ 30 * P.W := by
  refine (hmin.trans ?_).trans P.bound_price
  have hn : 0 ≤ realVec (hide P.D P.x) := fun i ↦ by simpa using hide_nonneg P.D P.nn i
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (P.split.dominates i) (hn i)

end SplitData
end GroupOptimization.TrimodularIP.RepresentativeCode

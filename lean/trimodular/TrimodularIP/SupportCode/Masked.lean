import TrimodularIP.Toolkit.BoxCode
import TrimodularIP.Algorithm.PositionCost
import TrimodularIP.SearchCode.Projection

/-! # The dual box problem restricted to a mask -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {r : Vec ℤ m} {x : Vec ℚ m} {y : Vec ℝ n}
  {S U : Finset (Fin m)} {b : ℚ}

def Agrees (A : Mat ℤ m n) (r : Vec ℤ m) (a : Vec ℝ m) :=
  ∀ y : Vec ℝ n, a ⬝ᵥ (realMat A *ᵥ y) = realVec r ⬝ᵥ (realMat A *ᵥ y)

def Admits (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) (b : ℚ) (S : Finset (Fin m)) :=
  ∃ a : Vec ℝ m, support a ⊆ (S : Set (Fin m)) ∧ Agrees A r a ∧ cost a (LP.toReal x) ≤ (b : ℝ)

def keep (S : Finset (Fin m)) (A : Mat ℤ m n) :=
  Matrix.of fun i j ↦ if i ∈ S then A i j else 0

def system (S : Finset (Fin m)) (A : Mat ℤ m n) := stack (keep S A) (-keep S A)

def target (A : Mat ℤ m n) (r : Vec ℤ m) := intVec ℚ (r ᵥ* A)

def bounds (x : Vec ℚ m) := Fin.append x x

def run (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) (S : Finset (Fin m)) :=
  LP.call Toolkit.engine (overQ (system S A)) (bounds x) (target A r)

theorem target_eq (A : Mat ℤ m n) (r : Vec ℤ m) (y : Vec ℝ n) :
    LP.toReal (target A r) ⬝ᵥ y = realVec r ⬝ᵥ (realMat A *ᵥ y) := by
  rw [target,LP.cast_int,dotProduct_mulVec]
  congr 1
  ext j
  simp [realMat,vecMul,dotProduct]

theorem keep_apply (S : Finset (Fin m)) (A : Mat ℤ m n) (y : Vec ℝ n) (i : Fin m) :
    (realMat (keep S A) *ᵥ y) i = if i ∈ S then (realMat A *ᵥ y) i else 0 := by
  by_cases h : i ∈ S <;> simp [realMat,mulVec,dotProduct,keep,h]

theorem keep_dot {a : Vec ℝ m} (hs : support a ⊆ (S : Set (Fin m))) (A : Mat ℤ m n)
    (y : Vec ℝ n) : a ⬝ᵥ (realMat (keep S A) *ᵥ y) = a ⬝ᵥ (realMat A *ᵥ y) := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [keep_apply]
  split
  · rfl
  rename_i hn
  rw [show a i = 0 by exact not_ne_iff.mp fun h ↦ hn (hs h),zero_mul,zero_mul]

theorem system_apply (S : Finset (Fin m)) (A : Mat ℤ m n) (y : Vec ℝ n) :
    realMat (system S A) *ᵥ y =
      Fin.append (realMat (keep S A) *ᵥ y) (-(realMat (keep S A) *ᵥ y)) := by
  ext i
  cases i using Fin.addCases <;>
    simp only [system,mulVec,realMat,dotProduct,Matrix.map_apply,stack_left,stack_right,
      Fin.append_left,Fin.append_right,Pi.neg_apply,Matrix.neg_apply,map_neg,neg_mul,sum_neg_distrib]

theorem box_iff (S : Finset (Fin m)) (A : Mat ℤ m n) (y : Vec ℝ n) (x : Vec ℚ m) :
    realMat (system S A) *ᵥ y ≤ LP.toReal (bounds x) ↔
      -(LP.toReal x) ≤ realMat (keep S A) *ᵥ y ∧ realMat (keep S A) *ᵥ y ≤ LP.toReal x := by
  rw [system_apply]
  simp only [Pi.le_def,Fin.forall_fin_add,bounds,LP.toReal,ratVec,Fin.append_left,
    Fin.append_right,Pi.neg_apply,neg_le]
  exact and_comm

theorem bounds_nonneg (hx : 0 ≤ x) : 0 ≤ bounds x := by
  intro i
  cases i using Fin.addCases <;> simp only [bounds,Fin.append_left,Fin.append_right] <;> exact hx _

theorem run_valid (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) (S : Finset (Fin m)) :
    LP.Valid (overQ (system S A)) (bounds x) (target A r) (run A r x S) :=
  LP.call_valid Toolkit.certified.1 _ _ _

end GroupOptimization.TrimodularIP.UnitBox.SupportCode

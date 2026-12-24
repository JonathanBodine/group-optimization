import TrimodularIP.RepresentativeCode.Equations
import TrimodularIP.Sites.MarkRounding
import TrimodularIP.Toolkit.BoxCode

/-! # Testing equalities of mark sums on a TU kernel -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}
open Representatives Sites Circuits RepresentativeCode
variable {p k : ℕ} {S U : Finset (Fin n)}

def indicator (S : Finset (Fin n)) : Vec ℤ n := fun j ↦ if j ∈ S then 1 else 0

theorem realIndicator (S : Finset (Fin n)) : realVec (indicator S) = marks S := by
  ext i
  by_cases h : i ∈ S <;> simp [indicator,marks,h]

theorem image_null (A : Mat ℤ m n) :
    RepresentativeCode.image (Resign.project (overQ A)) = null A := by
  rw [image_project]
  have e : RepresentativeCode.extend (overQ A) = realMat A := by
    ext i j; simp [RepresentativeCode.extend,overQ,realMat]
  ext x
  rw [kernel_iff,e]
  rfl

theorem projected_unit (ht : A.IsTotallyUnimodular) :
    UnitSpace (RepresentativeCode.image (Resign.project (overQ A))) :=
  (image_null A).symm ▸ UnitSpace.of_null ht

def tests (ht : A.IsTotallyUnimodular) := (integralColumns (projected_unit ht))ᵀ

theorem tests_tu (ht : A.IsTotallyUnimodular) : (tests ht).IsTotallyUnimodular :=
  (integralTU _).transpose

theorem tests_null (ht : A.IsTotallyUnimodular) : null (tests ht) = orth (null A) := by
  rw [tests,← orth_columns_eq_null,integralRange,image_null]

theorem tests_eq (ht : A.IsTotallyUnimodular) (S U : Finset (Fin n)) (p : ℕ) :
    tests ht *ᵥ indicator S = (p : ℤ) • (tests ht *ᵥ indicator U) ↔
    ∀ x ∈ null A, ∑ j ∈ S, x j = (p : ℝ) * ∑ j ∈ U, x j := by
  have h : realVec (indicator S - (p : ℤ) • indicator U) =
      marks S - (p : ℝ) • marks U := by
    rw [← realIndicator,← realIndicator]
    ext j; simp
  rw [← sub_eq_zero,← mulVec_smul,← mulVec_sub]
  have e : ∀ z, tests ht *ᵥ z = 0 ↔ realVec z ∈ null (tests ht) := by
    intro z
    change _ ↔ realMat (tests ht) *ᵥ realVec z = 0
    simp [funext_iff,mulVec,dotProduct,realMat,← Int.cast_mul,← Int.cast_sum]
  rw [e,tests_null,h]
  change (∀ x ∈ null A, _ ⬝ᵥ x = 0) ↔ _
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,marks_dot,sub_eq_zero]

structure SplitInput (A : Mat ℤ m n) (S : Finset (Fin n)) (p : ℕ) : Prop where
  tu : A.IsTotallyUnimodular
  pos : 0 < p
  integral : IntegralOn (null A) ((p : ℝ)⁻¹ • marks S)

def Balance (A : Mat ℤ m n) (S : Finset (Fin n)) (p k : ℕ) (U : Finset (Fin n)) :=
  ∀ x ∈ null A, ∑ i ∈ U, x i = (k : ℝ) * (((p : ℝ)⁻¹ • marks S) ⬝ᵥ x)

namespace SplitInput

variable (H : SplitInput A S p)

include H

theorem initial : Balance A S p p S := by
  intro x _
  rw [smul_dotProduct,smul_eq_mul,marks_dot,mul_inv_cancel_left₀]
  exact_mod_cast H.pos.ne'

theorem exists_part (h : Balance A S p k U) (hk : 0 < k) :
    ∃ W ⊆ U, Balance A S p 1 W := by
  obtain ⟨W,hw,he⟩ := select_one_part (UnitSpace.of_null H.tu) (UnitSpace.of_orth_null H.tu)
    H.integral U hk h
  exact ⟨W,hw,fun x hx ↦ by simpa using he x hx⟩

def base := (H.exists_part H.initial H.pos).choose

theorem base_spec : Balance A S p 1 H.base :=
  (H.exists_part H.initial H.pos).choose_spec.2

def target := tests H.tu *ᵥ indicator H.base

theorem target_eq : tests H.tu *ᵥ indicator S = (p : ℤ) • H.target := by
  apply (tests_eq H.tu S H.base p).mpr
  intro x hx
  rw [H.base_spec x hx,Nat.cast_one,one_mul,H.initial x hx]

theorem balance_iff : tests H.tu *ᵥ indicator U = H.target ↔ Balance A S p 1 U := by
  have e := tests_eq H.tu U H.base 1
  simp only [Nat.cast_one,one_smul,one_mul] at e
  rw [target,e]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [H.base_spec x hx]

end SplitInput

end GroupOptimization.TrimodularIP.Toolkit

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import GroupOptimization.Circuits.Rational
import Mathlib.Algebra.Order.Floor.Ring

/-! # Passing from integral price tests to real conic generation

First price an integer functional by rational combinations of the defining
inequalities. To test separation by a real price vector, round a large
multiple upwards. The candidate generators are all nonnegative.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Matrix Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem conical {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : J → I → R) (z : I → R)
    (h : ∀ c : I → R, (∀ j, 0 ≤ A j ⬝ᵥ c) → 0 ≤ z ⬝ᵥ c) :
    ∃ w : J → R, (∀ j, 0 ≤ w j) ∧ ∀ i, z i = ∑ j, w j * A j i := by
  let M : Matrix (Unit ⊕ J) I R := Matrix.of (Sum.elim (fun _ ↦ z) fun j ↦ -A j)
  let b : Unit ⊕ J → R := Sum.elim (fun _ ↦ -1) fun _ ↦ 0
  have no : ¬ ∃ c, M *ᵥ c ≤ b := by
    rintro ⟨c,hc⟩
    have non := h c (fun j ↦ by simpa [M,b,mulVec,dotProduct] using hc (.inr j))
    have neg : z ⬝ᵥ c ≤ -1 := hc (.inl ())
    linarith
  obtain ⟨y,hy,eq,lt⟩ := (Matrix.not_exists_mulVec_le_iff M b).mp no
  have pos : 0 < y (.inl ()) := by simpa [dotProduct,b,Fintype.sum_sum_type] using lt
  refine ⟨fun j ↦ y (.inr j) / y (.inl ()),fun j ↦ div_nonneg (hy _) pos.le,fun i ↦ ?_⟩
  have hi := congrFun eq i
  simp [vecMul,dotProduct,M,Fintype.sum_sum_type] at hi
  apply mul_left_cancel₀ pos.ne'
  rw [mul_sum]
  simp_rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']
  linarith

private theorem clearQ (x : I → ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = d * x i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  change ∀ i, ∃ a : ℤ, algebraMap ℤ ℚ a = (d : ℤ) • x i at hd
  choose z hz using hd
  have nz : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp d.property
  refine ⟨(d : ℤ) * ((d : ℤ) : ℚ),mul_self_pos.mpr nz,fun i ↦ (d : ℤ) * z i,fun i ↦ ?_⟩
  have e : (z i : ℚ) = (d : ℤ) * x i := by simpa [zsmul_eq_mul] using hz i
  rw [Int.cast_mul,e,mul_assoc]

theorem real_price (A : J → I → ℤ) (z : I → ℝ)
    (hz : ∀ j, 0 ≤ ∑ i, (A j i : ℝ) * z i) (c : I → ℤ)
    (hc : ∀ x : I → ℤ, (∀ j, 0 ≤ A j ⬝ᵥ x) → 0 ≤ c ⬝ᵥ x) :
    0 ≤ ∑ i, (c i : ℝ) * z i := by
  have rat (v : I → ℚ) (hv : ∀ j, 0 ≤ ∑ i, (A j i : ℚ) * v i) :
      0 ≤ ∑ i, (c i : ℚ) * v i := by
    obtain ⟨d,hd,x,hx⟩ := clearQ v
    have cast (a : I → ℤ) : ((a ⬝ᵥ x : ℤ) : ℚ) = d * ∑ i, (a i : ℚ) * v i := by
      simp [dotProduct,hx,mul_sum,mul_left_comm]
    have h := hc x fun j ↦ by
      have h := mul_nonneg hd.le (hv j)
      rw [← cast] at h
      exact_mod_cast h
    apply nonneg_of_mul_nonneg_right _ hd
    rw [← cast]
    exact_mod_cast h
  obtain ⟨w,hw,eq⟩ := conical (fun j i ↦ (A j i : ℚ)) (fun i ↦ (c i : ℚ)) rat
  have e (i : I) : (c i : ℝ) = ∑ j, (w j : ℝ) * (A j i : ℝ) := by exact_mod_cast eq i
  simp_rw [e,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact sum_nonneg fun j _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (hw j)) (hz j)

theorem real_generators (A : J → I → ℤ) (B : K → I → ℤ) (z : I → ℝ)
    (hz : ∀ j, 0 ≤ ∑ i, (A j i : ℝ) * z i) (nn : ∀ i, 0 ≤ z i)
    (non : ∀ k i, 0 ≤ B k i)
    (test : ∀ c x : I → ℤ, (∀ j, 0 ≤ A j ⬝ᵥ x) → (∀ k, 0 ≤ c ⬝ᵥ B k) → 0 ≤ c ⬝ᵥ x) :
    ∃ w : K → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ i, z i = ∑ k, w k * (B k i : ℝ) := by
  apply conical
  intro y hy
  by_contra! neg
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ i, z i) / -(z ⬝ᵥ y))
  have lt := (div_lt_iff₀ (neg_pos.mpr neg)).mp hn
  let c (i : I) := ⌈(n : ℝ) * y i⌉
  have ok (k : K) : 0 ≤ c ⬝ᵥ B k := by
    rw [dotProduct_comm]
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hy k)
    simp only [dotProduct,mul_sum,mul_left_comm (n : ℝ)] at h
    have h' := h.trans (sum_le_sum (s := univ) fun i _ ↦
      mul_le_mul_of_nonneg_left (Int.le_ceil ((n : ℝ) * y i)) (show 0 ≤ (B k i : ℝ) by exact_mod_cast non k i))
    unfold dotProduct c
    exact_mod_cast h'
  have a := real_price A z hz c fun x hx ↦ test c x hx ok
  have s : 0 ≤ ∑ i, ((n : ℝ) * y i + 1) * z i :=
    a.trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (nn i))
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum] at s
  change 0 ≤ (n : ℝ) * (y ⬝ᵥ z) + ∑ i, z i at s
  rw [dotProduct_comm y z] at s
  linarith

end GroupOptimization.GeneralDeltaIP.AstraWalks

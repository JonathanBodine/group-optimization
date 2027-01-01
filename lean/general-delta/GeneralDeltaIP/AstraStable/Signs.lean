import GeneralDeltaChallenges.AstraBlocking
import GeneralDeltaIP.DualPrice.Basic

/-! # Preserving the signs of real supermodular inequalities over the rationals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open Matrix

variable {I V : Type} [Fintype I] [Fintype V]

theorem rational_signs (A : Matrix I V ℚ) (x : V → ℝ)
    (h : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ 0) :
    ∃ y : V → ℚ, (∀ i, A i ⬝ᵥ y ≤ 0) ∧
      ∀ i, ∑ j, (A i j : ℝ) * x j < 0 → A i ⬝ᵥ y < 0 := by
  let b : I → ℚ := fun i ↦ if ∑ j, (A i j : ℝ) * x j < 0 then -1 else 0
  suffices ∃ y, A *ᵥ y ≤ b by
    obtain ⟨y,hy⟩ := this
    refine ⟨y,fun i ↦ (hy i).trans ?_,fun i e ↦ (hy i).trans_lt ?_⟩
    · unfold b
      split <;> norm_num
    simp [b,e]
  by_contra hn
  obtain ⟨w,hw,he,lt⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hn
  have nz (j) : ∑ i, (w i : ℝ) * (A i j : ℝ) = 0 := by
    have t := congrFun he j
    simp only [vecMul,dotProduct,Pi.zero_apply] at t
    have b := congrArg (Rat.castHom ℝ) t
    simpa only [map_sum,map_zero,map_mul,Rat.coe_castHom] using b
  have z : ∑ i, (w i : ℝ) * (∑ j, (A i j : ℝ) * x j) = 0 := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [sum_comm]
    simp [← Finset.sum_mul,nz]
  have p := (sum_eq_zero_iff_of_nonpos (fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.mpr (hw i)) (h i))).mp z
  apply lt.not_ge
  refine sum_nonneg fun i _ ↦ ?_
  unfold b
  split
  · rename_i e
    have q := (mul_eq_zero.mp (p i (mem_univ _))).resolve_right e.ne
    have t : w i = 0 := by exact_mod_cast q
    simp [t]
  simp

def pair (a b c d : V) : V → ℚ := fun i ↦
  (if i = a then 1 else 0) + (if i = b then 1 else 0) -
    (if i = c then 1 else 0) - (if i = d then 1 else 0)

theorem pair_real (a b c d : V) (x : V → ℝ) :
    ∑ i, (pair a b c d i : ℝ) * x i = x a + x b - x c - x d := by
  have t (P : Prop) [Decidable P] : ((if P then (1:ℚ) else 0 : ℚ) : ℝ) = if P then 1 else 0 := by split <;> simp
  simp [pair,t,ite_mul,add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem pair_rat (a b c d : V) (x : V → ℚ) :
    pair a b c d ⬝ᵥ x = x a + x b - x c - x d := by
  simp [pair,dotProduct,ite_mul,add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem replace (x : V → ℝ) :
    ∃ y : V → ℚ, ∀ a b c d, x a + x b ≤ x c + x d →
      y a + y b ≤ y c + y d ∧ (x a + x b < x c + x d → y a + y b < y c + y d) := by
  let R := {s : V × V × V × V // x s.1 + x s.2.1 ≤ x s.2.2.1 + x s.2.2.2}
  let A : Matrix R V ℚ := Matrix.of fun s ↦ pair s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2
  have h (s : R) : ∑ i, (A s i : ℝ) * x i ≤ 0 := by
    simp only [A,of_apply,pair_real]
    linarith [s.2]
  obtain ⟨y,t,p⟩ := rational_signs A x h
  refine ⟨y,fun a b c d e ↦ ?_⟩
  let s : R := ⟨(a,b,c,d),e⟩
  have w := t s
  have v := p s
  change pair a b c d ⬝ᵥ y ≤ 0 at w
  change (∑ i, (pair a b c d i : ℝ) * x i) < 0 → pair a b c d ⬝ᵥ y < 0 at v
  rw [pair_rat] at w
  rw [pair_real,pair_rat] at v
  exact ⟨by linarith,fun i ↦ by linarith [v (by linarith)]⟩

end GroupOptimization.GeneralDeltaIP.Astra.StableSets

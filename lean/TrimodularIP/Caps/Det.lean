import TrimodularIP.Linkage.Joint

/-! # Determinants of order four and five used in §7 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

omit [Fintype ι] in
theorem stacked_center (i : κ) (x : Fin n → ℝ) :
    (stacked D F *ᵥ x) (.inr i) = -centered F i x := by
  simp only [centered, LinearMap.neg_apply, neg_neg]
  rfl

theorem centeredMinor (h : MassRows D F γ) (hu : Joint D u)
    {s : ℕ} (w : Fin s → κ) (g : Fin s → τ) :
    |(Matrix.of fun i j ↦ centered F (w i) (u (g j))).det| ≤ 1 := by
  let A := Matrix.of fun i j ↦ centered F (w i) (u (g j))
  have hb := hu.minor h (Sum.inr ∘ w) g
  simp only [Function.comp_apply,stacked_center] at hb
  change |(-A).det| ≤ 1 at hb
  rw [Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hb
  exact hb

theorem det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
       (-1 : ℝ)^0 * A 0 0 *
      (!![A 1 1, A 1 2, A 1 3;
          A 2 1, A 2 2, A 2 3;
          A 3 1, A 3 2, A 3 3]).det
     + (-1 : ℝ)^1 * A 0 1 *
      (!![A 1 0, A 1 2, A 1 3;
          A 2 0, A 2 2, A 2 3;
          A 3 0, A 3 2, A 3 3]).det
     + (-1 : ℝ)^2 * A 0 2 *
      (!![A 1 0, A 1 1, A 1 3;
          A 2 0, A 2 1, A 2 3;
          A 3 0, A 3 1, A 3 3]).det
     + (-1 : ℝ)^3 * A 0 3 *
      (!![A 1 0, A 1 1, A 1 2;
          A 2 0, A 2 1, A 2 2;
          A 3 0, A 3 1, A 3 2]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  repeat' apply congrArg₂ (fun a b : ℝ ↦ a + b)
  all_goals
    refine congrArg (fun q : Matrix (Fin 3) (Fin 3) ℝ ↦ _ * q.det) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 1000000 in
theorem det5 (A : Matrix (Fin 5) (Fin 5) ℝ) : A.det =
       (-1 : ℝ)^0 * A 0 0 *
      (!![A 1 1, A 1 2, A 1 3, A 1 4;
          A 2 1, A 2 2, A 2 3, A 2 4;
          A 3 1, A 3 2, A 3 3, A 3 4;
          A 4 1, A 4 2, A 4 3, A 4 4]).det
     + (-1 : ℝ)^1 * A 0 1 *
      (!![A 1 0, A 1 2, A 1 3, A 1 4;
          A 2 0, A 2 2, A 2 3, A 2 4;
          A 3 0, A 3 2, A 3 3, A 3 4;
          A 4 0, A 4 2, A 4 3, A 4 4]).det
     + (-1 : ℝ)^2 * A 0 2 *
      (!![A 1 0, A 1 1, A 1 3, A 1 4;
          A 2 0, A 2 1, A 2 3, A 2 4;
          A 3 0, A 3 1, A 3 3, A 3 4;
          A 4 0, A 4 1, A 4 3, A 4 4]).det
     + (-1 : ℝ)^3 * A 0 3 *
      (!![A 1 0, A 1 1, A 1 2, A 1 4;
          A 2 0, A 2 1, A 2 2, A 2 4;
          A 3 0, A 3 1, A 3 2, A 3 4;
          A 4 0, A 4 1, A 4 2, A 4 4]).det
     + (-1 : ℝ)^4 * A 0 4 *
      (!![A 1 0, A 1 1, A 1 2, A 1 3;
          A 2 0, A 2 1, A 2 2, A 2 3;
          A 3 0, A 3 1, A 3 2, A 3 3;
          A 4 0, A 4 1, A 4 2, A 4 3]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  repeat' apply congrArg₂ (fun a b : ℝ ↦ a + b)
  all_goals
    refine congrArg (fun q : Matrix (Fin 4) (Fin 4) ℝ ↦ _ * q.det) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

end GroupOptimization.TrimodularIP.Caps

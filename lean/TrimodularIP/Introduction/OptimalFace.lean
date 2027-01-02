import TrimodularIP.Introduction.Unimodular

/-! # Passing a unimodular LP optimum to an integer solution

The objective exposes a nonempty face whenever an LP optimizer is
given. Neither boundedness of the feasible region nor a vertex is
needed. The zero objective gives feasibility transfer.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Introduction

open Matrix IP Polyhedra Circuits

variable {m n : ℕ} {A : Mat ℤ m n} {b : Vec ℤ m}

/-- An attained LP optimum is attained at an integral feasible point
for the same objective, even for a real objective row. -/
theorem optimalFace_integral {c x : Vec ℝ n} (h : RankMinors A 1)
    (hx : realMat A *ᵥ x ≤ realVec b)
    (ho : ∀ y, realMat A *ᵥ y ≤ realVec b → c ⬝ᵥ y ≤ c ⬝ᵥ x) :
    ∃ z : Vec ℤ n, A *ᵥ z ≤ b ∧ c ⬝ᵥ realVec z = c ⬝ᵥ x := by
  let P := feasible (realMat A) (realVec b)
  have hf : Face P (P ∩ {y | c ⬝ᵥ y = c ⬝ᵥ x}) := by
    refine ⟨⟨x,hx,rfl⟩,?_,Set.inter_subset_left,?_⟩
    · intro y hy z hz a d ha hd hs
      refine ⟨feasible_convex _ _ hy.1 hz.1 ha hd hs,?_⟩
      change c ⬝ᵥ (a • y + d • z) = c ⬝ᵥ x
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hy.2,hz.2,
        smul_eq_mul,smul_eq_mul,← add_mul,hs,one_mul]
    · rintro y hy z hz w hw ⟨a,d,ha,hd,hs,rfl⟩
      refine ⟨hy,?_⟩
      change c ⬝ᵥ y = c ⬝ᵥ x
      by_contra hne
      have ht := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((ho y hy).lt_of_ne hne) ha)
        (mul_le_mul_of_nonneg_left (ho z hz) hd.le)
      have he : c ⬝ᵥ (a • y + d • z) = c ⬝ᵥ x := hw.2
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at he
      rw [← add_mul,hs,one_mul,he] at ht
      exact ht.false
  obtain ⟨z,hz,he⟩ := face_integral h hf
  refine ⟨z,fun i ↦ ?_,he⟩
  have hi := hz i
  rw [← realVec_mulVec,realVec_apply,realVec_apply] at hi
  exact_mod_cast hi

theorem feasible_integral {x : Vec ℝ n} (h : RankMinors A 1)
    (hx : realMat A *ᵥ x ≤ realVec b) :
    ∃ z : Vec ℤ n, A *ᵥ z ≤ b := by
  obtain ⟨z,hz,_⟩ := optimalFace_integral (c := 0) h hx (by simp)
  exact ⟨z,hz⟩

end GroupOptimization.TrimodularIP.Introduction

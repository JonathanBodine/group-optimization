import GroupOptimization.RAM.Eliminate

/-!
# Gram systems and arbitrary nonsingular matrices

Given an injective rational matrix T, the program computes both the
Gram determinant and the inverse of the Gram matrix. The left inverse
of T is then obtained by multiplying on the right by its transpose.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Matrix Elimination

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ u, Matrix (Fin (n u)) (Fin (n u)) ℚ}
  {T : ∀ u, Matrix (Fin (m u)) (Fin (n u)) ℚ}

theorem gramMatrix (hT : SP E (fun u ↦ .mat (T u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat ((T u)ᵀ * T u)) := by
  refine hn.vec fun D l hi ↦ (hn.pull l).vector fun F k hj ↦ ?_
  exact (((hT.pull l).matrixColumn hi).pull k).dot ((hT.pull (k.trans l)).matrixColumn hj)

theorem gramInverse (hT : SP E (fun u ↦ .mat (T u))) (hn : SP E (fun u ↦ .idx (n u)))
    (ht : ∀ u, Function.Injective (T u).mulVec) :
    SP E (fun u ↦ .pair (.rat ((T u)ᵀ * T u).det) (.mat ((T u)ᵀ * T u)⁻¹)) :=
  (hT.gramMatrix hn).eliminate (fun u ↦ gram_regular _ (ht u))

theorem leftInverse (hT : SP E (fun u ↦ .mat (T u))) (hn : SP E (fun u ↦ .idx (n u)))
    (ht : ∀ u, Function.Injective (T u).mulVec) :
    SP E (fun u ↦ .mat (((T u)ᵀ * T u)⁻¹ * (T u)ᵀ)) := by
  refine (hT.gramInverse hn ht).snd.share fun D l h _ ↦ ?_
  refine hn.pull l |>.vec fun F k hi ↦ (hT.len.pull (k.trans l)).vector fun J r hj ↦ ?_
  exact (((h.pull k).line hi).pull r).dot ((hT.pull (r.trans (k.trans l))).line hj)

theorem invertQ (hA : SP E (fun u ↦ .mat (A u)))
    (ha : ∀ u, (A u).det ≠ 0) : SP E (fun u ↦ .mat (A u)⁻¹) := by
  have hi : ∀ u, Function.Injective (A u).mulVec :=
    fun u ↦ mulVec_injective_of_det_ne_zero (ha u)
  refine (hA.leftInverse hA.len hi).congr fun u ↦ congrArg Value.mat ?_
  symm
  apply inv_eq_left_inv
  rw [Matrix.mul_assoc]
  apply nonsing_inv_mul
  rw [det_mul, det_transpose, isUnit_iff_ne_zero]
  exact mul_ne_zero (ha u) (ha u)

end GroupOptimization.GroupSFM.Machine.Run

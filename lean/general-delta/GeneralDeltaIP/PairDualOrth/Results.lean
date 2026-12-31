import GeneralDeltaChallenges.PairDualReading

/-! # Complementary readings annihilate the endpoint space -/

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Signal Relations Border Finset Matrix

variable {n : ℕ} {S T : Type} (P : Road n S T)

private def integrated : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 2) :=
  Matrix.of fun i ↦ integrate (P.base i)

private theorem read_true (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    against P x (i,true) = (integrated P *ᵥ x) i := by
  simp [against,complementary,integrated,mulVec,dotProduct]

private theorem read_false (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    against P x (i,false) = (integrated P *ᵥ x) i + x i := by
  simp [against,complementary,integrated,mulVec,dotProduct,add_mul,sum_add_distrib,ite_mul]

private theorem integrate_first [Fintype T] (y : Bits (Fin (n+1))) :
    offset P y 0 = y ᵥ* integrated P := by
  funext i
  simp only [offset,integrate,evaluate,vecMul,dotProduct,
    integrated,of_apply,mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun r j ↦
    y r * (if (j : Fin n).val < i.val then P.base r j else 0))]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val < i.val <;> simp [h]

theorem orthogonal : Orthogonal := by
  intro n S T _ P
  refine ⟨?_,?_,?_⟩
  · intro x y same
    funext i
    have h := congrFun same (i,true)
    have k := congrFun same (i,false)
    rw [read_true,read_true] at h
    rw [read_false,read_false,h] at k
    exact add_left_cancel k
  · intro x y
    funext i
    exact dotProduct_add _ _ _
  intro x y
  have local_sum (i : Fin (n+1)) :
      (∑ b, against P x (i,b) * ends P y 0 (i,b)) =
        y i * (integrated P *ᵥ x) i + (y ᵥ* integrated P) i * x i := by
    simp only [Fintype.sum_bool,read_true,read_false,ends,integrate_first,
      Bool.false_eq_true,↓reduceIte,add_zero]
    rw [mul_add,add_mul,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,
      mul_comm (x i),mul_comm _ (y i)]
  rw [dotProduct,Fintype.sum_prod_type]
  simp_rw [local_sum]
  rw [sum_add_distrib]
  change y ⬝ᵥ (integrated P *ᵥ x) + (y ᵥ* integrated P) ⬝ᵥ x = 0
  rw [← dotProduct_mulVec,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.PairDual

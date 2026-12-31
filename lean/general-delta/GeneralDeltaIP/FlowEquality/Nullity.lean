import GeneralDeltaChallenges.FlowEqualityLink

/-! # Bounding the nullity of a complementary block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U I J L : Type} [Field K] [Fintype U] [Fintype I] [Fintype J] [Fintype L]

omit [Fintype I] in
private theorem rank_of_common (M : Matrix I J K) (N : Matrix L J K)
    (h : ∀ x, M *ᵥ x = 0 → N *ᵥ x = 0 → x = 0) :
    Fintype.card J ≤ M.rank + Fintype.card L := by
  let f := M.mulVecLin.rangeRestrict.prod N.mulVecLin
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact h x (congrArg (fun p ↦ p.1.val) hx) (congrArg Prod.snd hx)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_pi] at bound
  exact bound

theorem nullity [DecidableEq U] (A : Matrix U U K) (unit : IsUnit A.det)
    (X Y D : Finset U) (clean : CleanMinor A ((univ \ X) \ D) ((univ \ Y) \ D)) :
    X.card ≤ (A⁻¹.submatrix ((↑) : Y → U) ((↑) : X → U)).rank + D.card := by
  rw [← Fintype.card_coe X,← Fintype.card_coe D]
  apply rank_of_common _ (A⁻¹.submatrix ((↑) : D → U) ((↑) : X → U))
  intro x yzero dzero
  let v : U → K := (A⁻¹.submatrix id ((↑) : X → U)) *ᵥ x
  have av : A *ᵥ v = (1 : Matrix U U K).submatrix id ((↑) : X → U) *ᵥ x := by
    unfold v
    rw [mulVec_mulVec]
    congr 1
    rw [← A.mul_nonsing_inv unit]
    rfl
  have support (i : U) (hi : i ∉ (univ \ Y) \ D) : v i = 0 := by
    by_cases hd : i ∈ D
    · exact congrFun dzero ⟨i,hd⟩
    by_cases hy : i ∈ Y
    · exact congrFun yzero ⟨i,hy⟩
    exact (hi (by simp [hd,hy])).elim
  have z : v = 0 := by
    apply funext
    apply clean v support
    intro i hi
    have no := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    rw [sum_subset (subset_univ _) (fun j _ hj ↦ by rw [support j hj,mul_zero])]
    change (A *ᵥ v) i = 0
    rw [av]
    apply sum_eq_zero
    intro j _
    have diff : i ≠ j.val := fun e ↦ no (e.symm ▸ j.property)
    simp [diff]
  rw [z,mulVec_zero] at av
  ext i
  have h := congrFun av.symm i
  simpa [mulVec,dotProduct,Matrix.one_apply,Subtype.val_injective.eq_iff,ite_mul] using h

end GroupOptimization.GeneralDeltaIP.Flow.Equality

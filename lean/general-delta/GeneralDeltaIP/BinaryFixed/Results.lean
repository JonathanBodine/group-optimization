import GeneralDeltaChallenges.BinaryTable

/-! # Fixed vectors and dimension of a reduced binary table -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Matrix Finset Module

variable {r n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)}

theorem mem_space_iff (A : Matrix (Fin r) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    x ∈ space A ↔ ∃ c, c ᵥ* A = x := by
  simp only [space,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
  rfl

theorem Reduced.read_pivot (red : Reduced B) (x : Fin n → ZMod 2)
    {j : Fin n} (hj : j ∈ pivots B) : (x ᵥ* B) j = x j := by
  change ∑ i, x i * B i j = x j
  simp [red j hj]

theorem fixed : Fixed := by
  intro n B red x
  rw [mem_space_iff,residual,sub_eq_zero]
  constructor
  · rintro ⟨c,rfl⟩
    rw [vecMul_eq_sum c B,vecMul_eq_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ pivots B
    · rw [← vecMul_eq_sum,red.read_pivot c hi]
    have zero : B i = 0 := by simpa [pivots] using hi
    simp [zero]
  exact fun h ↦ ⟨x,h.symm⟩

theorem dimension : Dimension := by
  intro n B red
  let v : ↥(pivots B) → Fin n → ZMod 2 := fun i ↦ B i.val
  have span : space B = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ pivots B
      · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      have zero : B i = 0 := by simpa [pivots] using hi
      exact (show B.row i = 0 from zero).symm ▸ Submodule.zero_mem _
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have independent : LinearIndependent (ZMod 2) v := by
    refine Fintype.linearIndependent_iff.mpr fun c zero j ↦ ?_
    have entry (i : ↥(pivots B)) : v i j.val = if i = j then 1 else 0 := by
      simp [v,red _ j.property]
    simpa [sum_apply,entry] using congrFun zero j.val
  rw [span,finrank_span_eq_card independent,Fintype.card_coe]

end GroupOptimization.GeneralDeltaIP.BinaryCode

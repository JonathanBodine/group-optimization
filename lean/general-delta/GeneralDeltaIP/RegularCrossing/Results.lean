import GeneralDeltaChallenges.RegularCuts

/-! # The two crossing rectangles of a reduced binary table -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Matrix Module BinaryCode

private theorem rank_add {I J : Type} [Fintype I] [Fintype J]
    (A B : Matrix I J (ZMod 2)) (rows : ∀ i, A.row i = 0 ∨ B.row i = 0)
    (cols : ∀ j, A.col j = 0 ∨ B.col j = 0) :
    (A + B).rank = A.rank + B.rank := by
  let W := fun M : Matrix I J (ZMod 2) ↦ Submodule.span (ZMod 2) (Set.range M.row)
  have mem (M) (i) : M.row i ∈ W M := Submodule.subset_span ⟨i,rfl⟩
  have pair (i) : (A+B).row i = A.row i + B.row i := rfl
  have parts (i) : A.row i ∈ W (A+B) ∧ B.row i ∈ W (A+B) := by
    have h := mem (A+B) i
    rw [pair] at h
    rcases rows i with z|z
    · rw [z,zero_add] at h
      exact ⟨by rw [z]; exact Submodule.zero_mem _,h⟩
    rw [z,add_zero] at h
    exact ⟨h,by rw [z]; exact Submodule.zero_mem _⟩
  have sum : W (A+B) = W A ⊔ W B := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,mem A i,_,mem B i,(pair i).symm⟩
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (parts i).1
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (parts i).2
  have vanish (M : Matrix I J (ZMod 2)) (j) (zero : M.col j = 0) :
      W M ≤ LinearMap.ker (LinearMap.proj j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun zero i
  have meet : W A ⊓ W B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    funext j
    rcases cols j with z | z
    · exact LinearMap.mem_ker.mp (vanish A j z hx.1)
    exact LinearMap.mem_ker.mp (vanish B j z hx.2)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (W A) (W B)
  rw [← sum,meet,finrank_bot,add_zero] at dim
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  exact dim

theorem crossing : Crossing := by
  intro n B red S
  let A := rect B S Sᶜ
  let C := (rect B Sᶜ S)ᵀ
  have sep (i : ↥S) (j : ↥(Sᶜ)) : i.val ≠ j.val :=
    fun eq ↦ (Finset.mem_compl.mp j.property) (eq ▸ i.property)
  have zero (i) (h : i ∉ pivots B) : B i = 0 := by simpa [pivots] using h
  have rows (i : ↥S) : A.row i = 0 ∨ C.row i = 0 := by
    by_cases hi : i.val ∈ pivots B
    · right
      funext j
      exact (red _ hi j.val).trans (ite_eq_right (sep i j).symm)
    exact Or.inl (funext fun j ↦ congrFun (zero _ hi) j.val)
  have cols (j : ↥(Sᶜ)) : A.col j = 0 ∨ C.col j = 0 := by
    by_cases hj : j.val ∈ pivots B
    · left
      funext i
      exact (red _ hj i.val).trans (ite_eq_right (sep i j))
    exact Or.inr (funext fun i ↦ congrFun (zero _ hj) i.val)
  rw [← rank_transpose (rect B Sᶜ S)]
  exact rank_add A C rows cols

end GroupOptimization.GeneralDeltaIP.RecoverRegular

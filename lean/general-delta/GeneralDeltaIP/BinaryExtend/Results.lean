import GeneralDeltaChallenges.BinaryTable

/-! # Extending a reduced binary table by one row -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix
open scoped Classical

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)} {w : Fin n → ZMod 2} {p : Fin n}

private theorem product_mem (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    x ᵥ* B ∈ space B := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

private theorem residual_zero_at (red : Reduced B) (x : Fin n → ZMod 2)
    (j : Fin n) (hj : j ∈ pivots B) : residual B x j = 0 := by
  simp [residual,vecMul,dotProduct,red j hj]

private theorem clear_reduced (red : Reduced B) (one : w p = 1)
    (zero : ∀ j ∈ pivots B, w j = 0) : Reduced (clear B w p) := by
  intro j hj i
  by_cases jp : j = p
  · subst j
    by_cases ip : i = p <;> simp [clear,ip,one]
  have old : j ∈ pivots B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun eq ↦ (mem_filter.mp hj).2 ?_⟩
    change (if j = p then w else B j - B j p • w) = 0
    simp [jp,eq]
  by_cases ip : i = p
  · subst i
    simp [clear,zero j old,Ne.symm jp]
  simp [clear,ip,zero j old,red j old i]

private theorem clear_space (empty : B p = 0) :
    space (clear B w p) = space B ⊔ Submodule.span (ZMod 2) {w} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (if i = p then w else B i - B i p • w) ∈ _
    have hw : w ∈ space B ⊔ Submodule.span (ZMod 2) {w} :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    split
    · exact hw
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩))
      (Submodule.smul_mem _ _ hw)
  have row (i) : (if i = p then w else B i - B i p • w) ∈ space (clear B w p) :=
    Submodule.subset_span ⟨i,rfl⟩
  have hw : w ∈ space (clear B w p) := by simpa using row p
  refine sup_le (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  rintro _ ⟨i,rfl⟩
  change B i ∈ _
  by_cases eq : i = p
  · rw [eq,empty]
    exact Submodule.zero_mem _
  have h : B i - B i p • w ∈ space (clear B w p) := by simpa [eq] using row i
  exact (sub_add_cancel (B i) (B i p • w)) ▸
    Submodule.add_mem _ h (Submodule.smul_mem _ _ hw)

theorem extend_ok : Extend := by
  intro n B red x
  have mem := product_mem B x
  unfold extend
  dsimp only
  split
  next h =>
    let p := (nz (residual B x)).min' h
    have ne : residual B x p ≠ 0 := (mem_filter.mp (min'_mem _ h)).2
    have empty : B p = 0 := by
      by_contra nz
      exact ne (residual_zero_at red x p (mem_filter.mpr ⟨mem_univ _,nz⟩))
    have one : residual B x p = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ne
    refine ⟨clear_reduced red one (residual_zero_at red x),?_⟩
    rw [clear_space empty]
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      exact Submodule.sub_mem _ (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton _))) (Submodule.mem_sup_left mem)
    refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    nth_rw 2 [← sub_add_cancel x (x ᵥ* B)]
    exact Submodule.add_mem _ (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton _))) (Submodule.mem_sup_left mem)
  next h =>
    have zero : residual B x = 0 := by
      funext j
      by_contra ne
      exact h ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    exact ⟨red,(sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((sub_eq_zero.mp zero).symm ▸ mem))).symm⟩

end GroupOptimization.GeneralDeltaIP.BinaryCode

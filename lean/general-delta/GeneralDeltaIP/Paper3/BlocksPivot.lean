import GeneralDeltaIP.Paper3.BlocksCuts

/-!
# One rank-one elimination, including its effect on arbitrary rectangles
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test

open Flow.Equality Matrix

variable {K I E : Type} [Field K] {M : Matrix I E K}
  {R R' : Set I} {C C' : Set E} {p : I → E}

def reduceAt (M : Matrix I E K) (i : I) (e : E) :=
  M - vecMulVec (M.col e) (fun j ↦ M i j / M i e)

theorem reduce_apply (M : Matrix I E K) (i r : I) (e j : E) :
    reduceAt M i e r j = M r j - M r e * (M i j / M i e) := rfl

theorem reduce_zero {i : I} {e : E} (nz : M i e ≠ 0) (j : E) :
    reduceAt M i e i j = 0 := by
  rw [reduce_apply,mul_div_cancel₀ _ nz,sub_self]

theorem reduce_preserves {i : I} {e : E} {W : Type} {a : I → W} {b : E → W}
    (before : ∀ r j, a r ≠ b j → M r j = 0) (nz : M i e ≠ 0) :
    ∀ r j, a r ≠ b j → reduceAt M i e r j = 0 := by
  intro r j ne
  have eq : a i = b e := by_contra fun h ↦ nz (before _ _ h)
  rw [reduce_apply,before _ _ ne]
  by_cases hit : a r = b e
  · have miss : a i ≠ b j := fun h ↦ ne (hit.trans (eq.symm.trans h))
    rw [before _ _ miss,zero_div,mul_zero,sub_zero]
  rw [before _ _ hit,zero_mul,sub_zero]

variable [Fintype I] [Fintype E]

omit [Fintype I] in
theorem price_reduce (M : Matrix I E K) (i : I) (e : E) :
    (M - reduceAt M i e).rank ≤ 1 := by
  rw [reduceAt,sub_sub_cancel]
  exact rank_vecMulVec_le _ _

theorem reduce_rank {i : I} {e : E} (nz : M i e ≠ 0) :
    (reduceAt M i e).rank < M.rank := by
  let V := Submodule.span K (Set.range M.col)
  let W := Submodule.span K (Set.range (reduceAt M i e).col)
  have sub : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have eq : (reduceAt M i e).col j = M.col j - (M i j / M i e) • M.col e := by
      ext r
      simp [reduce_apply,mul_comm]
    rw [eq]
    exact V.sub_mem (Submodule.subset_span (Set.mem_range_self j))
      (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self e)))
  have vanish : W ≤ LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (reduce_zero nz j)
  have strict : W < V := by
    refine lt_of_le_not_ge sub (fun ge ↦ nz ?_)
    exact LinearMap.mem_ker.mp (vanish (ge (Submodule.subset_span (Set.mem_range_self e))))
  rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
  exact Submodule.finrank_lt_finrank_of_lt strict

theorem reduce_rect {i : I} {e : E} (nz : M i e ≠ 0) (hi : i ∈ R) (he : e ∈ C) :
    (rect (reduceAt M i e) R C).rank < (rect M R C).rank := by
  have eq : rect (reduceAt M i e) R C = reduceAt (rect M R C) i e := by
    ext r j
    by_cases hr : r ∈ R <;> by_cases hj : j ∈ C <;> simp [reduce_apply,hr,hj,hi,he]
  rw [eq]
  exact reduce_rank (by simpa [hi,he] using nz)

omit [Fintype I] in
theorem price_chain (M N U : Matrix I E K) :
    (M-U).rank ≤ (M-N).rank + (N-U).rank := by
  simpa only [sub_add_sub_cancel] using rank_add (M-N) (N-U)

omit [Fintype I] in
theorem price_reverse (M N : Matrix I E K) : (N-M).rank ≤ (M-N).rank := by
  simpa using rank_scale (M-N) (-1 : K)

theorem Off.edit {W : Type} {a : I → W} {b : E → W} {Q : Set E}
    {q d : ℕ} {N : Matrix I E K} (off : Off M a b Q q) (loss : (M-N).rank ≤ d) :
    Off N a b Q (q+d) := by
  intro R C hc miss
  have h := (rect_rank (M-N) R C).trans loss
  rw [rect_sub] at h
  have eq : rect M R C - (rect M R C - rect N R C) = rect N R C := sub_sub_cancel _ _
  simpa only [eq] using (rank_diff (rect M R C) (rect M R C - rect N R C)).trans
    (Nat.add_le_add (off _ _ hc miss) h)

omit [Fintype I] in
theorem Off.mono {W : Type} {a : I → W} {b : E → W} {Q : Set E}
    {q d : ℕ} (off : Off M a b Q q) (le : q ≤ d) : Off M a b Q d :=
  fun R C hc miss ↦ (off R C hc miss).trans le

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3

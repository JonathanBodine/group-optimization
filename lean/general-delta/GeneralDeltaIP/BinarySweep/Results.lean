import GeneralDeltaChallenges.BinarySweep
import GeneralDeltaIP.BinaryExtend.Results

/-! # A reduced table spanning every row processed so far -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open scoped Classical

private theorem scan_ok {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (k : ℕ)
    (bound : k ≤ r) :
    Reduced (scan A k) ∧ space (scan A k) ≤ space A ∧
      ∀ j : Fin r, j.val < k → A j ∈ space (scan A k) := by
  induction k with
  | zero =>
    rw [scan]
    refine ⟨?_,?_,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    · intro j hj
      exact ((Finset.mem_filter.mp hj).2 rfl).elim
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.zero_mem _
  | succ k ih =>
    have lt : k < r := bound
    obtain ⟨red,sub,prev⟩ := ih lt.le
    rw [scan,dite_eq_left lt]
    obtain ⟨reduced,span⟩ := extend_ok _ red (A ⟨k,lt⟩)
    rw [span]
    refine ⟨reduced,sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨⟨k,lt⟩,rfl⟩)),?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with old | last
    · exact Submodule.mem_sup_left (prev j old)
    rw [show j = ⟨k,lt⟩ from Fin.ext last]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem sweep : Sweep := by
  intro r n A
  obtain ⟨red,sub,rows⟩ := scan_ok A r le_rfl
  refine ⟨red,le_antisymm sub (Submodule.span_le.mpr ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact rows j j.isLt

end GroupOptimization.GeneralDeltaIP.BinaryCode

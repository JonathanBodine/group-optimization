import GeneralDeltaIP.Saturation.Projection

/-!
# Extending a projection without decreasing its binary rank loss

Enlarge the label set by one coordinate visible on the rational kernel.
Rational rank increases and binary rank grows by at most one. Iteration
produces a full-rank projection with at least the original rank loss.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Binary

variable {ι K : Type} [Fintype ι] [Field K] (U : Submodule K (ι → K)) (S : Set ι)

/-- The extra rank comes from reading the new coordinate on the old kernel. -/
theorem finrank_project_insert (i : ι) :
    finrank K (project U (insert i S)) = finrank K (project U S) +
      finrank K ((U ⊓ LinearMap.ker (restrictCoords K S)).map
        (LinearMap.proj i : (ι → K) →ₗ[K] K)) := by
  let p : (ι → K) →ₗ[K] K := LinearMap.proj i
  have hk : (U ⊓ LinearMap.ker (restrictCoords K S)) ⊓ LinearMap.ker p =
      U ⊓ LinearMap.ker (restrictCoords K (insert i S)) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hx, hs⟩, hi⟩
      refine ⟨hx, funext ?_⟩
      rintro ⟨j, hj⟩
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact hi
      · exact congrFun hs ⟨j, hj⟩
    · rintro ⟨hx, hs⟩
      exact ⟨⟨hx, funext fun j => congrFun hs ⟨j, Set.mem_insert_of_mem _ j.property⟩⟩,
        congrFun hs ⟨i, Set.mem_insert i S⟩⟩
  have h := finrank_map_add_finrank_inf_ker (U ⊓ LinearMap.ker (restrictCoords K S)) p
  rw [hk] at h
  unfold p at h
  have := finrank_map_add_finrank_inf_ker U (restrictCoords K S)
  have := finrank_map_add_finrank_inf_ker U (restrictCoords K (insert i S))
  unfold project
  omega

theorem finrank_project_insert_le (i : ι) :
    finrank K (project U (insert i S)) ≤ finrank K (project U S) + 1 := by
  rw [finrank_project_insert, ← finrank_self K]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

theorem exists_finrank_project_insert_gt (h : finrank K (project U S) < finrank K U) :
    ∃ i, finrank K (project U S) < finrank K (project U (insert i S)) := by
  have hk : U ⊓ LinearMap.ker (restrictCoords K S) ≠ ⊥ := by
    intro he
    have hr := finrank_map_add_finrank_inf_ker U (restrictCoords K S)
    rw [he, finrank_bot, add_zero] at hr
    exact h.ne hr
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨i, ?_⟩
  rw [finrank_project_insert]
  apply Nat.lt_add_of_pos_right
  apply Nat.pos_of_ne_zero
  rw [Ne, Submodule.finrank_eq_zero]
  intro he
  apply hi
  have hm := Submodule.mem_map_of_mem
    (f := (LinearMap.proj i : (ι → K) →ₗ[K] K)) hx
  rw [he] at hm
  exact hm

/-- For rank loss it suffices to consider projections of full rational rank. -/
theorem exists_full_rank_projection (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    ∃ T : Set ι, S ⊆ T ∧ finrank ℚ (project L T) = finrank ℚ L ∧
      finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) ≤
        finrank ℚ L - finrank (ZMod 2) (project (modTwo L) T) := by
  by_cases he : finrank ℚ (project L S) = finrank ℚ L
  · exact ⟨S, Set.Subset.rfl, he, by rw [he]⟩
  have hlt := lt_of_le_of_ne (finrank_project_le L S) he
  obtain ⟨i, hi⟩ := exists_finrank_project_insert_gt L S hlt
  obtain ⟨T, hT, hr, hl⟩ := exists_full_rank_projection L (insert i S)
  have := finrank_project_insert_le (modTwo L) S i
  exact ⟨T, Set.Subset.trans (Set.subset_insert i S) hT, hr, by omega⟩
termination_by finrank ℚ L - finrank ℚ (project L S)
decreasing_by omega

end GroupOptimization.GeneralDeltaIP.Saturation

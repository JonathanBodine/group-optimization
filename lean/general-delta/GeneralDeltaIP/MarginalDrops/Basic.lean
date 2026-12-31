import GeneralDeltaChallenges.Market

/-! # Attainment and bounds for the remaining gain -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b : ℕ} {W : ℤ}

theorem Rules.left_witness (h : M.Rules b W) (P : Finset V) :
    ∃ U, M.C U ∧ Disjoint U P ∧ M.gain U = M.left P := by
  have mem : M.left P ∈ insert 0 ((univ.filter fun U ↦ M.C U ∧ Disjoint U P).image M.gain) :=
    max'_mem _ _
  rcases mem_insert.mp mem with eq | rest
  · exact ⟨∅, h.empty, by simp, by simp [gain, eq]⟩
  obtain ⟨U, hu, eq⟩ := mem_image.mp rest
  exact ⟨U, (mem_filter.mp hu).2.1, (mem_filter.mp hu).2.2, eq⟩

theorem le_left {U P : Finset V} (hc : M.C U) (sep : Disjoint U P) : M.gain U ≤ M.left P := by
  unfold left
  exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hc, sep⟩, rfl⟩))

theorem left_nonneg (M : Market V) (P : Finset V) : 0 ≤ M.left P := by
  unfold left
  exact le_max' _ _ (mem_insert_self _ _)

theorem Rules.left_le (h : M.Rules b W) (P : Finset V) : M.left P ≤ W := by
  obtain ⟨U, hu, _, eq⟩ := h.left_witness P
  exact eq.ge.trans (h.bound hu)

end GroupOptimization.GeneralDeltaIP.Stable.Market

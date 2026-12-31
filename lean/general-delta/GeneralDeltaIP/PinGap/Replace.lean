import GeneralDeltaIP.MarginalDrops.Basic

/-! # How far a small group of pins can reduce the maximum gain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b K r : ℕ}
    {W : ℤ} {P D U : Finset V}

theorem minimal_exists (M : Market V) (K : ℕ) : ∃ P, M.Minimal K P := by
  let A := univ.filter fun S : Finset V ↦ S.card ≤ K
  have ne : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨P,hp,low⟩ := exists_min_image A M.left ne
  have first : M.Best K P :=
    ⟨(mem_filter.mp hp).2,fun Q h ↦ low Q (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  obtain ⟨Q,hq,small⟩ := exists_min_image (univ.filter (M.Best K)) Finset.card
    ⟨P, mem_filter.mpr ⟨mem_univ _,first⟩⟩
  exact ⟨Q,(mem_filter.mp hq).2,fun R h ↦ small R (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem pinned_pos (h : M.Rules b W) (none : ¬ M.pins K) (few : P.card ≤ K) :
    0 < M.left P := by
  by_contra! le
  exact none ⟨P,few,fun _ f sep ↦ (le_left (h.real f) sep).trans le⟩

/-- Replace all pins hit by the feasible change with its transversal.
Intersecting an arbitrary avoiding set with the change yields no gain. -/
theorem replace (h : M.Rules b W) (P : Finset V) (good : M.F D) :
    ∃ Q : Finset V, Q.card ≤ (P \ D).card + b ∧
      M.left Q + M.gain D ≤ M.left (P \ D) := by
  obtain ⟨H,few,hit⟩ := h.hit good
  let Q := (P \ D) ∪ H
  refine ⟨Q, (card_union_le _ _).trans (Nat.add_le_add_left few _),?_⟩
  obtain ⟨U,hU,sep,eq⟩ := h.left_witness Q
  obtain ⟨left,right⟩ := disjoint_union_right.mp sep
  have meet := hit _ inter_subset_right (h.cap hU (h.real good)) (right.mono_left inter_subset_left)
  have dis : Disjoint D (P \ D) := disjoint_left.mpr fun _ hd hp ↦ (mem_sdiff.mp hp).2 hd
  have upper := le_left (h.cup hU (h.real good)) (disjoint_union_left.mpr ⟨left,dis⟩)
  have eqn : M.gain (U ∪ D) + M.gain (U ∩ D) = M.gain U + M.gain D :=
    sum_union_inter
  rw [← eq,← eqn]
  exact (add_le_of_nonpos_right meet).trans upper

end GroupOptimization.GeneralDeltaIP.Stable.Market

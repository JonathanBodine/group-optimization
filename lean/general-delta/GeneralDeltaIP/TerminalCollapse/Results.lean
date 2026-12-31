import GeneralDeltaChallenges.TerminalLift
import GeneralDeltaIP.TerminalPivot.Basic
import GeneralDeltaIP.Binary.Metric

/-! # Projecting two spokes to a common point -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Binary
open scoped Classical

theorem collapseSpokes : CollapseSpokes := by
  intro K _ _ _ S Q H e p R piv sp er el
  let T := outside S R
  obtain ⟨a, ha, b, hb, eq⟩ := sp.pairs e piv.mem.1 er el
  have ne : e ≠ 0 := fun h ↦ piv.mem.2 (h.symm ▸ H.zero_mem)
  have distinct : b ≠ a := by
    rintro rfl
    exact ne (eq.trans (twice _))
  constructor
  · have same : p a = p b := by
      have zero := (piv.shifts e piv.mem).trans (twice e)
      rw [eq, map_add] at zero
      exact (eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)
    have keep : p '' T ⊆ p '' (T \ {a}) := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases h : x = a
      · exact ⟨b, ⟨hb, distinct⟩, same.symm.trans (congrArg p h.symm)⟩
      exact ⟨x, ⟨hx,h⟩, rfl⟩
    have upper : (p '' T).ncard < 4 := by
      rw [← sp.card]
      exact lt_of_le_of_lt ((Set.ncard_le_ncard keep).trans Set.ncard_image_le)
        (Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun le ↦ (le ha).2 rfl⟩)
    have sub : lin T ≤ whole S Q :=
      (Submodule.span_mono Set.sdiff_subset).trans le_sup_right
    have ker : lin T ⊓ LinearMap.ker p ≤ lin {e} :=
      (inf_le_inf sub le_rfl).trans piv.ker.le
    have dim := Submodule.finrank_mono ker
    rw [show finrank (ZMod 2) (lin {e}) = 1 from finrank_span_singleton ne] at dim
    have rank := finrank_map_add_finrank_inf_ker (lin T) p
    have image : (lin T).map p = lin (p '' T) := by rw [lin, Submodule.map_span]
    rw [show finrank (ZMod 2) (lin T) = 4 from sp.rank, image] at rank
    have lower : finrank (ZMod 2) (lin (p '' T)) ≤ (p '' T).ncard :=
      finrank_span_le_ncard _ (Set.toFinite _)
    change (p '' T).ncard = 3
    omega
  by_cases ah : a ∈ H
  · have bh : b ∉ H := fun h ↦ piv.mem.2 (eq.symm ▸ H.add_mem ah h)
    exact ⟨a, ha.1, fun h ↦ ha.2 (h.symm ▸ R.zero_mem), e, piv.mem, b, ⟨hb.1,bh⟩,
      by rw [eq, add_assoc, twice, add_zero]⟩
  exact ⟨b, hb.1, fun h ↦ hb.2 (h.symm ▸ R.zero_mem), a, ⟨ha.1,ah⟩, e, piv.mem,
    by rw [eq, ← add_assoc, twice, zero_add]⟩

end GroupOptimization.GeneralDeltaIP.Terminal

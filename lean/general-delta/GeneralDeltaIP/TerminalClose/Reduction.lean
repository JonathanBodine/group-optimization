import GeneralDeltaIP.TerminalClose.Basic
import GeneralDeltaIP.TerminalInterface.Results
import GeneralDeltaIP.TerminalLines.Results

/-! # Spokes of the boundary interface are spokes of the original column set -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module

theorem smallCut_of_fourSpokes (four : FourSpokes) : SmallCut := by
  intro K _ _ _ M _ S X Y Q B t pub tr strong cut rank
  obtain ⟨L, R, split, left, right, closed⟩ := closeCut S X Y Q B cut strong
  obtain ⟨N, inst, v, intf⟩ := cutInterface S L R Q B t pub tr strong split
  have low : B ≤ lin L := split.meet.le.trans inf_le_left
  have high : B ≤ whole R Q := split.meet.le.trans inf_le_right
  have dim : finrank (ZMod 2) (lin L) = 4 := by rw [left, rank]
  obtain ⟨card, span, pairs⟩ := four L B v intf split.rank low dim
  have rest : R ⊆ S := by rw [split.rest]; exact Set.sdiff_subset
  have sub : whole R Q ≤ whole S Q := sup_le_sup le_rfl (Submodule.span_mono rest)
  have total : lin L ⊔ whole R Q = whole S Q := by
    refine le_antisymm (sup_le ((Submodule.span_mono split.sub).trans le_sup_right) sub)
      (sup_le (le_sup_left.trans le_sup_right) (Submodule.span_le.mpr ?_))
    intro x hx
    by_cases mem : x ∈ L
    · exact Submodule.mem_sup_left (Submodule.subset_span mem)
    have hr : x ∈ R := by rw [split.rest]; exact ⟨hx, mem⟩
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span hr))
  have out : outside S (whole R Q) = outside L B := by
    ext x
    constructor
    · rintro ⟨hs, hn⟩
      refine ⟨?_, fun hb ↦ hn (high hb)⟩
      by_contra notin
      have hr : x ∈ R := by rw [split.rest]; exact ⟨hs, notin⟩
      exact hn (Submodule.mem_sup_right (Submodule.subset_span hr))
    rintro ⟨hl, hn⟩
    exact ⟨split.sub hl, fun h ↦ hn (split.meet.ge ⟨Submodule.subset_span hl, h⟩)⟩
  rw [← right]
  refine ⟨le_sup_left, sub, ?_, out ▸ card, ?_, ?_⟩
  · have eq := Submodule.finrank_sup_add_finrank_inf_eq (lin L) (whole R Q)
    have meet : lin L ⊓ whole R Q = B := split.meet.symm
    rw [total, meet, split.rank, dim] at eq
    omega
  · rw [out, span, dim]
  rw [out, span]
  intro x hs hr hl
  have hb : x ∈ B := split.meet.ge ⟨hl, hr⟩
  exact pairs x hb (intf.traces.single intf.pub (closed x hs hb) hb)

end GroupOptimization.GeneralDeltaIP.Terminal

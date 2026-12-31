import GeneralDeltaChallenges.TerminalCuts
import GeneralDeltaIP.TerminalLink.Results

/-! # Inheriting order and linking the boundary across a separation -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]

private theorem restrict_sum {U V W B : Submodule (ZMod 2) K} {x : K} (eq : B = V ⊓ U)
    (sub : W ≤ V) (hx : x ∈ V) (hs : x ∈ U ⊔ W) : x ∈ B ⊔ W := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
  rw [eq]
  exact Submodule.mem_sup.mpr ⟨a, ⟨(V.add_mem_iff_left (sub hb)).mp hx, ha⟩, b, hb, rfl⟩

theorem inheritCut : InheritCut := by
  intro K _ _ _ S X Y Q B cut strong Z sub gap
  have decomp : S \ Z = Y ∪ (X \ Z) := by
    rw [cut.rest]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    have h₁ : x ∈ X → x ∈ S := @cut.sub x
    have h₂ : x ∈ Z → x ∈ X := @sub x
    tauto
  have transfer (x : K) (hx : x ∈ lin X) (hs : x ∈ whole (S \ Z) Q) :
      x ∈ whole (X \ Z) B := by
    rw [decomp, whole, lin, Submodule.span_union, ← sup_assoc] at hs
    exact restrict_sum cut.meet (Submodule.span_mono Set.sdiff_subset) hx hs
  have proper : whole (S \ Z) Q ≠ whole S Q := by
    intro full
    apply gap
    refine le_antisymm (sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset))
      (sup_le le_sup_left ?_)
    intro x hx
    apply transfer x hx
    rw [full]
    exact Submodule.mem_sup_right (Submodule.span_mono cut.sub hx)
  refine (strong Z (sub.trans cut.sub) proper).trans (Submodule.finrank_mono ?_)
  exact fun x hx ↦ ⟨hx.1, transfer x (Submodule.span_mono sub hx.1) hx.2⟩

theorem findLink : FindLink := by
  intro K _ _ _ S X Y Q B cut strong
  have bq : B ≤ whole Y Q := cut.meet.le.trans inf_le_right
  refine link Y B Q bq ?_
  intro U sub
  have decomp : S \ (X ∪ U) = Y \ U := by
    rw [cut.rest]
    ext
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  have all : X ∪ U ⊆ S :=
    Set.union_subset cut.sub (sub.trans (by rw [cut.rest]; exact Set.sdiff_subset))
  by_cases full : whole (S \ (X ∪ U)) Q = whole S Q
  · rw [← decomp, full]
    have ys : Y ⊆ S := by rw [cut.rest]; exact Set.sdiff_subset
    exact Submodule.finrank_mono (le_inf le_sup_left
      (bq.trans (sup_le_sup le_rfl (Submodule.span_mono ys))))
  have lower := strong (X ∪ U) all full
  rw [decomp] at lower
  rw [cut.rank]
  refine lower.trans (Submodule.finrank_mono ?_)
  have eq : B = whole Y Q ⊓ lin X := cut.meet.trans (inf_comm ..)
  have le : lin U ≤ whole Y Q := (Submodule.span_mono sub).trans le_sup_right
  intro x hx
  have hx' := hx.1
  rw [lin, Submodule.span_union] at hx'
  exact ⟨restrict_sum eq le ((show whole (Y \ U) Q ≤ whole Y Q from
    sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset)) hx.2) hx', hx.2⟩

end GroupOptimization.GeneralDeltaIP.Terminal

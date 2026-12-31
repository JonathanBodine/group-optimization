import GeneralDeltaIP.TerminalFiveTraces.Selection
import GeneralDeltaIP.TerminalTriangle.Results

/-! # Traces after adjoining five boundary edges

Each public word has a contribution from the selected boundary edges.
Realize that contribution using original columns whose entire boundary
lies in the selected span. The original trace then generates the word
by light vectors still in the new trace.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations

theorem fiveTraces : FiveTraces := by
  intro K _ _ _ M N _ _ S X Y Q B t v w d tr cut interface sp choice R sub
  let A := R ∩ Y
  let C := R ∩ five B w d
  have split : R = A ∪ C := by
    exact Set.Subset.antisymm (fun _ h ↦ (sub h).elim (fun k ↦ .inl ⟨h,k⟩)
      (fun k ↦ .inr ⟨h,k⟩)) (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have small : lin A ≤ whole Y Q := (Submodule.span_mono Set.inter_subset_right).trans le_sup_right
  have ys : Y ⊆ S := cut.rest ▸ Set.sdiff_subset
  rw [split,lin,Submodule.span_union]
  rintro _ ⟨x,⟨hx,hq⟩,rfl⟩
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨D,hd,hit,le⟩ := FiveTraces.select cut interface sp choice
    (show C ⊆ five B w d from Set.inter_subset_right) hz
  have gen := tr (A ∪ D) (Set.union_subset (Set.inter_subset_right.trans ys) (hd.trans cut.sub))
  have span : lin (A ∪ D) = lin A ⊔ lin D := Submodule.span_union _ _
  have meet : lin D ⊓ whole Y Q = lin D ⊓ B := by
    rw [cut.meet,boundary,← inf_assoc,inf_eq_left.mpr (Submodule.span_mono hd)]
  have incl : lin (A ∪ D) ⊓ Q ≤ (lin A ⊔ lin C) ⊓ Q := by
    rw [span,RimTrace.trim small (show Q ≤ whole Y Q from le_sup_left),meet]
    exact inf_le_inf_right _ (sup_le_sup_left le _)
  have mem : u+z ∈ lin (A ∪ D) ⊓ Q := by
    rw [span]
    exact ⟨Submodule.mem_sup.mpr ⟨u,hu,z,hit.1,rfl⟩,hq⟩
  apply Submodule.span_mono _ (gen (show t (u+z) ∈ (lin (A ∪ D) ⊓ Q).map t from ⟨_,mem,rfl⟩))
  exact fun _ hy ↦ ⟨Submodule.map_mono incl hy.1,hy.2⟩

end GroupOptimization.GeneralDeltaIP.Terminal

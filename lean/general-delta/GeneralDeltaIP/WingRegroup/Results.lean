import GeneralDeltaIP.WingRegroup.Partial

/-! # Reading disjoint groups of wings as blocks

Give each grouped coordinate its unique group as a label. The extra
label collects all ungrouped coordinates and is excluded from restoration.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Binary Block
open scoped Classical

namespace Regroup

theorem labels {ι C : Type} (p : ι → C) (F : Finset (Finset C))
    (dis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    ∃ q : ι → Option (Finset C), (∀ A ∈ F, fiber q (some A) = region p A) ∧
      region p (packed F) ⊆ region q (F.image some) := by
  have exists_label (i : ι) :
      ∃ t : Option (Finset C), ∀ A ∈ F, t = some A ↔ p i ∈ A := by
    by_cases h : ∃ A ∈ F, p i ∈ A
    · obtain ⟨A,ha,hi⟩ := h
      refine ⟨some A,fun B hb ↦ ⟨fun eq ↦ Option.some.inj eq ▸ hi,fun hj ↦ ?_⟩⟩
      exact congrArg some (by_contra fun ne ↦ disjoint_left.mp (dis A ha B hb ne) hi hj)
    exact ⟨none,fun A ha ↦ ⟨by simp,fun hi ↦ (h ⟨A,ha,hi⟩).elim⟩⟩
  choose q hq using exists_label
  refine ⟨q,fun A ha ↦ Set.ext fun i ↦ hq i A ha,?_⟩
  intro i hi
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp (show p i ∈ F.biUnion id from hi)
  exact mem_image.mpr ⟨A,ha,((hq i A ha).mpr h).symm⟩

end Regroup

theorem groupRestore : GroupRestore := by
  intro ι C κ _ _ _ B p I J Y Z F A pruned W slots prev
  obtain ⟨q,hq,cover⟩ := Regroup.labels p F pruned.disjoint
  refine Regroup.restore (F.image some) (slots.1.trans cover) ?_ prev
  intro t ht
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ht
  rw [hq D hd]
  exact ⟨slots.2.2 D hd,pruned.groups D hd⟩

end GroupOptimization.GeneralDeltaIP.Wing

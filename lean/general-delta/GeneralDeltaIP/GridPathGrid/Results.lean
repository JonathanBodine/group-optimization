import GeneralDeltaIP.GridPathGrid.Horizontal
import GeneralDeltaIP.GridLoop.Results

/-! # A path of row types yields the grid minor -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Function Binary Relations Mark Block
open scoped Classical

theorem pathGrid : PathGrid := by
  intro E T _ _ l n U Y F r c w p tab path size excluded
  let level := Fin.castLE size
  let g (a : Vertex n) := r (p a.1,level a.2)
  have pos (a : Vertex n) : (p a.1,level a.2) ∈ levelSet F l :=
    ⟨path.mem a.1,Set.mem_univ _⟩
  have inj : Injective g := by
    intro a b same
    have pair := tab.inj (pos a) (pos b) same
    apply Prod.ext
    · exact path.inj (congrArg Prod.fst pair)
    exact Fin.ext (congrArg (fun q : T × Fin l ↦ q.2.val) pair)
  let B := r '' levelSet F l
  let D := B \ Set.range g
  have sub : Set.range g ⊆ B := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,pos a,rfl⟩
  have rest : B \ D = Set.range g := by
    ext i
    have le : i ∈ Set.range g → i ∈ B := fun h ↦ sub h
    simp only [D,Set.mem_sdiff]
    tauto
  obtain ⟨basis,axes⟩ := tab.axes.retained tab.basis (show D ⊆ B from Set.sdiff_subset)
  change IsBasis (center U D) (B \ D) at basis
  change Axes (center U D) (B \ D) w at axes
  rw [rest] at basis axes
  apply (paddedExclusion n U D excluded).1.1
  apply PathGrid.minor inj basis
  intro i j
  obtain ⟨A,mem,pairs⟩ := path.pairs i
  refine ⟨c A (level j),PathGrid.horizontal inj basis axes i j _ ?_⟩
  intro a
  unfold g
  rw [tab.bit _ (path.mem a.1) _ _ mem]
  have order : level a.2 ≤ level j ↔ a.2 ≤ j := Iff.rfl
  simp only [order,pairs]

end GroupOptimization.GeneralDeltaIP.Grid

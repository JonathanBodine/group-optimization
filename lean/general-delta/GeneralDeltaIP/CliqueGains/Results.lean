import GeneralDeltaIP.CliqueGains.Split
import GeneralDeltaIP.CliqueComponents.Split

/-! # Refinement by coordinate components

Intersecting a component with the old cell of one of its coordinates
gives a nonempty closed subset. Minimality keeps the whole component
inside that cell, preserving both the public support and mark bounds.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations
open scoped Classical

private theorem parent {E C : Type} {t : E → E} {tag : E → C}
    (refinement : Refines t tag) (i : E) :
    ∃ c, t ⁻¹' {i} ⊆ tag ⁻¹' {c} := by
  by_cases hit : i ∈ Set.range t
  · obtain ⟨j,rfl⟩ := hit
    exact ⟨tag j,fun e h ↦ refinement e j h⟩
  exact ⟨tag i,fun e h ↦ (hit ⟨e,h⟩).elim⟩

theorem refineComponents : RefineComponents := by
  intro E C M _ _ A tag f cells
  obtain ⟨t,ind,comp⟩ := splitComponents A
  have refinement : Refines t tag := by
    intro i j same
    let S := t ⁻¹' {t j}
    let T := tag ⁻¹' {tag j}
    have closed : ClosedOn A (S ∩ T) := by
      intro x hx
      have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
        funext e
        by_cases h : e ∈ S <;> simp [Set.indicator,h]
      rw [eq]
      exact (comp j).2.1 _ (cells.1 {tag j} x hx)
    have eq := (comp j).2.2 _ Set.inter_subset_left ⟨j,rfl,rfl⟩ closed
    exact (eq.symm.subset (show i ∈ S from same)).2
  refine ⟨t,refinement,⟨ind,cells.2.1,?_⟩,comp⟩
  intro i
  obtain ⟨c,sub⟩ := parent refinement i
  obtain ⟨W,size,reads⟩ := cells.2.2 c
  exact ⟨W,size,fun x hx inside ↦ reads x hx (inside.trans sub)⟩

theorem splitCost : SplitCost := by
  intro E _ U Q k l display
  obtain ⟨C,M,_,fm,tag,A,W,f,sub,dist,visible,cells,marked⟩ := display
  obtain ⟨g,extra⟩ := gainSplit U W k sub dist
  obtain ⟨t,refinement,localCells,comp⟩ := refineComponents A tag f cells
  refine ⟨M,fm,t,A,W,f,g,sub,dist,visible,extra,localCells,comp,?_⟩
  intro i
  obtain ⟨c,inc⟩ := parent refinement i
  have bound := marked c
  rw [Nat.card_coe_set_eq] at bound ⊢
  exact (Set.ncard_le_ncard (Set.inter_subset_inter_right Q inc)).trans bound

end GroupOptimization.GeneralDeltaIP.Clique

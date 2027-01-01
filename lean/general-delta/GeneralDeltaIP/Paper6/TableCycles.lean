import GeneralDeltaIP.Paper6.TableMoves

/-! # One arc for each nonzero occurrence, with its own gain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

theorem real_steps (placed : Placed J) (h : D.Tight S z) :
    ∃ f, RealSteps D S f := by
  obtain ⟨y,conf⟩ := h.directions
  have exists_dart (l : ↥(used D S)) : ∃ d : Dart (Fin J.n), ∃ a b,
      a ≠ b ∧ D.step l = rootKey a b ∧ J.A (D.slot l) a = some d.tail ∧
        J.A (D.slot l) b = some d.head := by
    obtain ⟨a,b,ne,step⟩ := root_of_unit (conf l).1 (mem_filter.mp l.property).2
    have miss (k) (e : J.A (D.slot l) k = none) : rootKey a b k = 0 := by
      rw [← step]
      exact ((conf l).2 k).1 (placed.missing _ _ e _)
    cases aPlaced : J.A (D.slot l) a with
    | none => simpa [rootKey,ne] using miss a aPlaced
    | some x =>
      cases bPlaced : J.A (D.slot l) b with
      | none => simpa [rootKey,ne.symm] using miss b bPlaced
      | some y =>
        have diff : x.1 ≠ y.1 := by
          rcases x with ⟨u,c⟩
          rcases y with ⟨v,d⟩
          change u ≠ v
          rintro rfl
          exact ne (placed.separate _ _ _ _ _ _ aPlaced bPlaced)
        exact ⟨⟨x,y,diff⟩,a,b,ne,step,aPlaced,bPlaced⟩
  choose f ok using exists_dart
  exact ⟨f,ok⟩

theorem few_cycles [Fintype G] (placed : Placed J) (h : D.Tight S z) : FewCycles D S := by
  obtain ⟨f,hf⟩ := real_steps placed h
  let g := fun l : ↥(used D S) ↦ D.gain l
  have eq (l) : Values f l = D.delta l.val := by
    obtain ⟨a,b,_,step,x,y⟩ := hf l
    rw [Series.delta,step,root_emit,x,y,pin_atom,pin_atom]
    rfl
  have fl : ∑ l ∈ (used D S).attach, Values f l = 0 := by
    simp_rw [eq]
    rw [sum_attach]
    change ∑ l ∈ D.active S, D.delta l = 0
    rw [Series.active_eq (D := D) D.delta (fun i hi ↦ by simp [Series.delta,hi,emit_zero])]
    exact h.zero
  have sm : Trail.Thin (Values f) g (used D S).attach := by
    intro T _ flow gain
    have sub : T.image Subtype.val ⊆ S := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp l.property).1
    refine image_eq_empty.mp (h.minimal (T.image Subtype.val) sub ?_ ?_)
    · rw [sum_image Subtype.val_injective.injOn]
      simp_rw [eq] at flow
      exact flow
    rw [sum_image Subtype.val_injective.injOn]
    exact gain
  obtain ⟨L,le,w⟩ := Trail.cycleBound f g _ sm fl
  exact ⟨f,L,hf,le,w⟩

theorem quiet [Fintype G] (h : D.Tight S z) :
    (S.filter fun i ↦ D.step i = 0).card < Fintype.card G := by
  refine (h.minimal.hereditary (filter_subset _ _)).few_zero ?_
  exact fun j hj ↦ by simp [Series.delta,(mem_filter.mp hj).2,emit_zero]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

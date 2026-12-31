import GeneralDeltaIP.GroupRead.Clear
import GeneralDeltaIP.GroupLiteral.Parity
import GeneralDeltaIP.GroupSingle.Results
import GeneralDeltaIP.GroupTest.Results

/-! # Physical readings on fully active grouped sections

The detected marks either form the empty set or lie in a single group.
In the latter case the representative test selects the detected subset
or its complement in that group.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block Reading

theorem readLaws : ReadLaws := by
  intro E M I _ _ _ T L s r g C d even mx grp all
  choose f act inv using grp.cover
  have rep : Reps L g f := ⟨act,inv⟩
  let F := tests L g f d
  by_cases empty : F = ∅
  · left
    intro x hx zero
    obtain ⟨y,hy,cy,ry⟩ := Reading.clear grp all rep d x hx
    have zy : y = 0 := by
      apply congrArg Subtype.val (Representatives.unique grp rep (a₁ := ⟨y,hy⟩) (a₂ := 0) ?_)
      exact (cy.trans zero).trans (map_zero (codeMap E g)).symm
    change y (.inl d) = residual d F x at ry
    rw [zy,residual_apply,empty,parity_empty,add_zero] at ry
    exact ry.symm
  right
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have sub : F ⊆ fiber g (g a) := by
    intro b hb
    exact oneGroup T L s r g C d b (f (g b)) a (f (g a)) even mx grp
      (inv _).symm (inv _).symm hb ha
  have out : f (g a) ∈ fiber g (g a) \ F := ⟨inv _,off grp rep d _⟩
  rcases testRep T L s r g C d f a even mx grp rep ha with zero | bit
  · refine ⟨g a,F,⟨⟨a,ha⟩,sub,fun rev ↦ out.2 (rev out.1)⟩,reads_iff.mpr ?_⟩
    intro x hx
    obtain ⟨y,hy,_,ry⟩ := Reading.clear grp all rep d x hx
    exact ry.symm.trans (zero y hy)
  refine ⟨g a,fiber g (g a) \ F,⟨⟨_,out⟩,Set.sdiff_subset,fun rev ↦ (rev (sub ha)).2 ha⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,cy,ry⟩ := Reading.clear grp all rep d x hx
  have eq : residual d F x = parity (fiber g (g a)) (marks E M x) :=
    ry.symm.trans ((bit y hy).trans (congrFun cy _))
  rw [parity_diff sub,← eq,residual_apply,add_assoc,double_zero,add_zero]

end GroupOptimization.GeneralDeltaIP.Relations

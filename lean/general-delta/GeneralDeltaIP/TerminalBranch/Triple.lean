import GeneralDeltaChallenges.TerminalBranch
import GeneralDeltaIP.TerminalStar.Results
import GeneralDeltaIP.TerminalPivot.Basic
import GeneralDeltaIP.TerminalBranch.Results

/-! # Restoring three points from the triangle on their pair sums -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

private theorem common_end {V : Type} [Fintype V] {x y : Bits V}
    (hx : Simple x) (hy : Simple y) (sum : Simple (x+y)) (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ v, (∃ i, x = pair i v) ∧ ∃ j, y = pair j v := by
  obtain ⟨a,b,rfl⟩ := hy.resolve_left ny
  have ne : a ≠ b := by rintro rfl; exact ny (self_pair _)
  rcases Star.meets ne nx sum with ha|hb
  · exact ⟨a,Star.end_at hx ha,b,add_comm ..⟩
  exact ⟨b,Star.end_at hx hb,a,rfl⟩

theorem triangleDraw : TriangleDraw := by
  intro K _ _ _ M _ S Q H t triple drawing
  obtain ⟨V,inst,h,inj,agree,simple⟩ := drawing
  have incl : H ≤ whole (replaceThree S H) Q := by
    exact triple.span.ge.trans (sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left))
  have faithful : Set.InjOn h (H : Set K) := inj.mono incl
  obtain ⟨a,b,c,ab,ac,_,shape⟩ := Set.ncard_eq_three.mp triple.card
  have ha : a ∈ outside S H := by simp [shape]
  have hb : b ∈ outside S H := by simp [shape]
  have hc : c ∈ outside S H := by simp [shape]
  have edge {x y} (hx : x ∈ outside S H) (hy : y ∈ outside S H) : Simple (h (x+y)) :=
    simple _ (.inr ⟨Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy),
      triple.cross hy hx⟩)
  have nz {x} (hx : x ∈ outside S H) (ne : a ≠ x) : h (x+a) ≠ 0 := by
    intro eq
    have zero := faithful (triple.cross ha hx) H.zero_mem (eq.trans (map_zero h).symm)
    exact ne ((eq_neg_of_add_eq_zero_right zero).trans (minus_eq x))
  have sum : Simple (h (b+a) + h (c+a)) := by
    rw [← map_add,add_add_add_comm,twice,add_zero]
    exact edge hb hc
  obtain ⟨v,bv,cv⟩ := common_end (edge hb ha) (edge hc ha) sum (nz hb ab) (nz hc ac)
  refine branch S Q H a t h triple.toHyper ha faithful agree
    (fun x hx mem ↦ simple x (.inl ⟨hx,mem⟩)) ⟨v,?_⟩
  rw [shape]
  rintro _ (rfl|rfl|rfl)
  · exact ⟨v,by rw [twice,map_zero,self_pair]⟩
  · exact bv
  exact cv

end GroupOptimization.GeneralDeltaIP.Terminal

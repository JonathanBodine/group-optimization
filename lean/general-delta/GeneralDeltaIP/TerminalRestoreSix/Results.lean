import GeneralDeltaIP.TerminalRestoreSix.Support
import GeneralDeltaIP.TerminalAvoid.Results
import GeneralDeltaIP.TerminalBlock.Line

/-! # Recovering the sixth edge of a boundary clique

A nonsimple reading would yield a rooted assignment with at least three
odd roots. No added column could be internal to that assignment. The
remaining internal columns lie in the original list, where the omitted
edge can be realized as a line, contradicting the assignment obstruction.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations

theorem restoreSix : RestoreSix := by
  intro K _ _ _ M N _ _ S X Y Q B t v w d pub tr cut interface sp choice strong
    V _ h sk x hx simple
  by_cases zero : x = 0
  · exact .inl (by rw [zero,map_zero])
  have nw := (sp.2.2.2 x hx).mp simple
  by_cases eq : x = d
  · subst x
    by_contra bad
    let T := Y ∪ five B w d
    have inside : B ≤ whole Y Q := cut.meet.le.trans inf_le_right
    have hd : d ∈ whole T Q :=
      (show whole Y Q ≤ whole T Q from
        sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left)) (inside hx)
    have span := fourOfFive B w d cut.rank sp.1 sp.2.1 hx zero nw
    obtain ⟨four,bound⟩ := Restoring.support_bound span hx
      (fun y hy ↦ sk.edges y (.inr hy)) bad
    obtain ⟨g,root,many⟩ := parityMove T Q t h sk strong d hd (by omega)
    have inner : Inner T h d g := ⟨root.restrictTo sk hd,many⟩
    have miss := avoidFour T Q t h sk d hd four g inner
    have sub : internal T h g ⊆ Y := by
      intro y hy
      rcases hy.1 with old|added
      · exact old
      have nz : h y ≠ 0 := fun eq ↦ added.2.1 (sk.inj
        (Submodule.mem_sup_right (Submodule.subset_span hy.1))
        (Submodule.zero_mem (whole T Q)) (eq.trans (map_zero _).symm))
      exact (miss y hy nz (bound y added.1)).elim
    have line : IsLine S (whole Y Q) d := by
      obtain ⟨D,ds,read⟩ := interface.lines d hx simple
      refine ⟨D,ds.trans cut.sub,?_⟩
      rw [cut.meet,boundary,← inf_assoc,inf_eq_left.mpr (Submodule.span_mono ds)] at read
      exact read
    have ys : Y ⊆ S := cut.rest ▸ Set.sdiff_subset
    exact obstruct T Q t h sk pub d hd g inner
      (traceLine S _ Q (whole Y Q) t d tr (sub.trans ys)
        ((Submodule.span_mono sub).trans le_sup_right) le_sup_left line)
  exact sk.edges x (.inr ⟨hx,zero,nw,eq⟩)

end GroupOptimization.GeneralDeltaIP.Terminal

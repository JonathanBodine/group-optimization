import GeneralDeltaChallenges.TerminalInterface
import GeneralDeltaIP.TerminalCuts.Results
import GeneralDeltaIP.TerminalProject.Results

/-! # A projection that also reads all physical points of the boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem Split.outside [Fintype K] (cut : Split S X Y Q B) : ¬ lin X ≤ B := by
  intro sub
  apply cut.right
  refine le_antisymm (sup_le_sup le_rfl (Submodule.span_mono
    (by rw [cut.rest]; exact Set.sdiff_subset))) (sup_le le_sup_left (Submodule.span_le.mpr ?_))
  intro x hx
  by_cases mem : x ∈ X
  · exact (cut.meet.le.trans inf_le_right) (sub (Submodule.subset_span mem))
  exact Submodule.mem_sup_right (Submodule.subset_span (show x ∈ Y from
    by rw [cut.rest]; exact ⟨hx,mem⟩))

theorem projectCut : ProjectCut := by
  intro K _ _ _ M _ S X Y Q B t pub tr st cut
  obtain ⟨I,sub,hb,hq,full⟩ := findLink S X Y Q B cut st
  have subS := sub.trans (show Y ⊆ S by rw [cut.rest]; exact Set.sdiff_subset)
  have same : B = boundary X I Q := by rw [boundary,full]; exact cut.meet
  obtain ⟨u,inj,ev,tu,fixes,_⟩ := projectTraces S X I Q B t pub tr cut.sub subS same hb hq
  exact ⟨u,inj,ev,tu,inheritCut S X Y Q B cut st,fixes⟩

end GroupOptimization.GeneralDeltaIP.Terminal

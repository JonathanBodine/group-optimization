import GeneralDeltaIP.QuotientList.Results
import GeneralDeltaIP.QuotientRefine.Results
import GeneralDeltaIP.QuotientInherited.Results
import GeneralDeltaIP.QuotientFrame.Results
import GeneralDeltaIP.GridPoints.Basic

/-! # The graph of marks on connected pieces of small shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem connectedGraph : ConnectedGraph := by
  intro E _ U P reg orient
  obtain ⟨W,C,inst,t,pol,part,_,drawing⟩ :=
    graphicList U U 0 P reg (le_of_eq (distance_self U)) orient
  obtain ⟨p,refines,same,clean⟩ := refinement W t
  have small (c) : cutOrder W (fiber t c) ≤ 2 := by
    rcases pol with rfl|rfl
    · exact (part c).1
    rw [cutOrder_dual]
    exact (part c).1
  have fine (i) : cutOrder W (fiber p i) ≤ 2 := by
    by_cases active : i ∈ Set.range p
    · obtain ⟨e,rfl⟩ := active
      exact (inherited W t p refines same e).trans (small _)
    have emp : fiber p i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ active ⟨e,he⟩
    rw [emp]
    exact (cutOrder_le_finrank_project W ∅).trans ((Grid.rank_empty W).trans_le (by decide))
  obtain ⟨M,mi,s,f,showing⟩ := display W p fine
  refine ⟨W,C,M,inst,mi,t,p,s,f,pol,part,refines,same,clean,fine,showing,
    frameOn W p s f clean showing,graph W p s f showing ?_⟩
  rwa [same]

end GroupOptimization.GeneralDeltaIP.QuotientDevice

import GeneralDeltaChallenges.ScenerySite
import GeneralDeltaIP.SceneryStart.Results
import GeneralDeltaIP.SceneryBefore.Results
import GeneralDeltaIP.SceneryCuts.Results
import GeneralDeltaIP.SceneryCollapse.Results

/-! # Passing from graph windows to strip tests -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

theorem toFan : FanCut := fanCutOf before

theorem toRing : RingCut := ringCutOf before

theorem thinOf : Thin := by
  intro E V M N _ G S p v D A B P c w win hc narrow I _ j X Y Z L strict
  exact narrow _ _ Y Z L (visible G S p v D A B P c j X win hc strict)

theorem applyWindows : ApplyWindows := by
  intro E V M _ G S p C L s w wins pass J N _ _ q v D inj size _
  have few : (Set.range q).ncard ≤ s := by
    rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨A,B,win,dis,off,run⟩ := wins (Set.range q) few
  refine ⟨A,B,dis,off,?_⟩
  intro P sub narrow
  obtain ⟨c,hc⟩ := collapseExists G (A ∩ P)
  exact pass A B P c win hc (run P sub c hc (thinOf G S p v D A B P c w win hc narrow))

theorem site : Site := by
  intro E V _ _ n m s w G S p D div cases
  obtain ⟨support,shift,free,eq⟩ := splitResult G S p D div
  refine ⟨V,inferInstance,n,G.a,G.b,p,shore G S p,support,shift,free,eq,?_⟩
  rcases cases with fan | ⟨order,ring⟩
  · exact Or.inl (applyWindows G S p _ _ s w fan (toFan G S p))
  exact Or.inr ⟨order,applyWindows G S p _ _ s w ring (toRing G S p)⟩

end GroupOptimization.GeneralDeltaIP.Scenery

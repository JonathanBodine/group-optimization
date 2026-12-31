import GeneralDeltaChallenges.SceneryWindow
import GeneralDeltaIP.SceneryCollapse.Results

/-! # Strip contractions leave the prescribed contacts in place -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem windowFix : WindowFix := by
  intro E V M G S A B P p c win h
  have fix (x : V) (hx : x ∉ WallGraph.vertices G.a G.b A) : c x = x := by
    apply (collapseFix h).2.1
    rintro (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact hx (.inl ⟨e,he.1,rfl⟩)
    · exact hx (.inr ⟨e,he.1,rfl⟩)
  exact ⟨fun _ he ↦ win.graph (.inl he.1),
    fun v hv ↦ fix _ (fun h' ↦ Set.disjoint_left.mp win.rim h' hv),
    fun i ↦ fix _ (win.roots i)⟩

end GroupOptimization.GeneralDeltaIP.Scenery

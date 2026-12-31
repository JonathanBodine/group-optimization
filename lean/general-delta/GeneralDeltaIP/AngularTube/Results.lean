import GeneralDeltaChallenges.AngularTube
import GeneralDeltaIP.JourneyPosts.Results
import GeneralDeltaIP.JourneyAssemble.Results
import GeneralDeltaIP.JourneyOrdered.Results

/-! # Assembling a rooted cylinder from ordered roads and ring connections -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open Journey Traversal

theorem tubeOf (connect : Connect) : Tube := by
  intro E V F _ _ _ m n a b p y c d q r atlas size h k R nest fences paths large
  obtain ⟨Q,s,proper⟩ := ordered (t := h+1) a b p _ R nest paths large
  choose C links using fun j : Fin (h+1) ↦ connect atlas size Q (R (s j)) (fences (s j))
  have hit (i) (j : Fin (h+1)) : meets ((R ∘ s) j) (Q.line i).used := by
    obtain ⟨x,hx,hc⟩ := (links j).first i
    exact ⟨x,(links j).onRing i hc,hx⟩
  obtain ⟨A,posts⟩ := radial Q (R ∘ s) hit proper
  exact assemble Q (R ∘ s) A C posts (fun _ _ ne ↦ nest.apart (s.injective.ne ne)) links

theorem diskOf (tube : Tube) : Disk := by
  intro E V F _ _ _ m n a b p y c d q r atlas t k R nest fences paths large size
  exact tube atlas (by omega) (h := t+1) R nest fences paths large

end GroupOptimization.GeneralDeltaIP.Angular

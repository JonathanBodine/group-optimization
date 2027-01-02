import TrimodularChallenges.Finite
import TrimodularIP.Sites.ProjectionContract
import TrimodularIP.Obstruction.Finite

/-! # Lemma 6.11 under the local site hypotheses -/

namespace GroupOptimization.TrimodularIP

theorem localFiniteObstruction : LocalFiniteObstruction := by
  obtain ⟨N,hN⟩ := Obstruction.finite
  refine ⟨N,?_⟩
  intro A h he S hs
  simp only [h.hit_iff,h.covered_iff]
  exact hN h.localData he S hs

end GroupOptimization.TrimodularIP

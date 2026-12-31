import GeneralDeltaChallenges.Scenery
import GeneralDeltaChallenges.WallGraphModel
import GeneralDeltaChallenges.GridBounds

/-! # Width witnessed by a grid model among the physical labels of a scene -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Binary

def GridMinor : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
    (R : Grid.Vertex n → Set V),
    WallGraph.Model G.a G.b (G.graph ∩ S) (Interior.left : Grid.Edge n → Grid.Vertex n)
      Interior.right R →
    HasMinor (project (total G) S) (Grid.gradient n)

def GridWide : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
    (R : Grid.Vertex n → Set V),
    WallGraph.Model G.a G.b (G.graph ∩ S) (Interior.left : Grid.Edge n → Grid.Vertex n)
      Interior.right R →
    n ≤ 6 * branchWidth (project (total G) S)

end GroupOptimization.GeneralDeltaIP.Scenery

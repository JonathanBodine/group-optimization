import GeneralDeltaChallenges.WallGraphBars

/-! # Lifting the two kinds of site separation to a crossing of actual edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def CarryAcross : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (E : Set V) (x y w : ℕ) (v z : Site h) (m n : Tracks.Mark W.d)
    (J : Set V), Disjoint E (Set.range W.nodes) → anchorAt W m v → anchorAt W n z →
    Tied a b Set.univ J → W.nodes m ∈ J → W.nodes n ∈ J →
    J ⊆ insert (W.nodes m) (insert (W.nodes n) E) →
    AcrossH x y w v z ∨ AcrossV x y w v z → Tile W E x y w

def Escaping : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
    Fit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
    ¬ Divides W R D → Tile W (vents W D (Set.range R.nodes)) x y w

end GroupOptimization.GeneralDeltaIP.WallGraph

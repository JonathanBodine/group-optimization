import GeneralDeltaChallenges.Mirror

/-! # Stable cuts with bounded local overlap -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Finset
open scoped Classical

def MirrorCuts : Prop :=
  ∀ q R : ℕ, ∃ a : ℕ, ∀ t : ℕ, ∃ K : ℕ, ∀ {V : Type} [Fintype V] (G : Mirror V),
    G.Pack univ q → ¬ G.Short univ K →
    ∃ D : Fin t → Finset V, (∀ i, G.Stable (D i) ∧ ¬ G.Bad (univ \ D i)) ∧
      ∀ v, (univ.filter fun i ↦ ∃ w ∈ D i, G.Near univ R v w).card ≤ a

end GroupOptimization.GeneralDeltaIP.Terrain

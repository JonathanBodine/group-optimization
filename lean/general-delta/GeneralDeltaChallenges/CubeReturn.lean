import GeneralDeltaChallenges.CubeDegree

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def Repeat : Prop :=
  ∀ (K : Type) [AddCommGroup K] [Fintype K] (d : ℕ), ∃ n : ℕ,
    ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
    ∀ f : Finset V → K, Degree d f →
    ∃ T ⊆ S, T.Nonempty ∧ f T = f ∅

def Separate : Prop :=
  ∀ (K G : Type) [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
    (p q d : ℕ), p.Coprime q → (∀ k : K, p • k = 0) → (∀ g : G, q • g = 0) →
    ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
    ∀ (f : Finset V → K) (g : Finset V → G), Degree d f → Degree d g →
    (∀ i ∈ S, f {i} ≠ f ∅) → ∃ T ⊆ S, g T = g ∅ ∧ f T ≠ f ∅

end GroupOptimization.GeneralDeltaIP.PolyHit

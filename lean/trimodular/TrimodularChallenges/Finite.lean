module

public import TrimodularChallenges.Projection

/-! # Lemma 6.11 · A local finite obstruction -/

@[expose] public section
namespace GroupOptimization.TrimodularIP
open scoped Classical

/-- The bound precedes all dimensions and data. Pair linkage is common
membership in a projected hit set. Only H1 and H2 are assumed. -/
def LocalFiniteObstruction : Prop :=
  ∃ N : ℕ, ∀ A : SiteSystem, A.Local → A.Excludes →
    ∀ S ⊆ A.I, (∀ i ∈ S, A.Hit {i}) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ A.Hit {i,j}) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → ¬ A.Covered {i,j,k}) →
    S.card ≤ N

end GroupOptimization.TrimodularIP

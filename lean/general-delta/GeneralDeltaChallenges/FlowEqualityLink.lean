import GeneralDeltaChallenges.FlowEqualityLow
import GeneralDeltaChallenges.LoosePorts

/-! # Linkages give lower bounds on port transfer ranks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset DirectedPaths
open scoped Classical

variable {K U : Type} [Field K]

def CleanMinor (B : Matrix U U K) (S T : Finset U) :=
  ∀ x : U → K, (∀ i, i ∉ T → x i = 0) → (∀ i ∈ S, ∑ j ∈ T, B i j * x j = 0) →
    ∀ i, x i = 0

def SkewMinor : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (p : ℕ),
    (lift (Set.range f)).Pack univ p →
    ∀ A X Y, X ⊆ A → Y ⊆ A → PartialCover (Edge (directed f)) A X Y →
    ∃ (D : Finset (State V)) (B : Matrix (State V) (State V) ℂ),
      D.card ≤ p ∧ D ⊆ (A \ X) ∩ (A \ Y) ∧ Bᵀ = -B ∧
      (∀ i j, B i j ≠ 0 → i ∈ A ∧ j ∈ A ∧ Edge (directed f) i j) ∧
      CleanMinor B ((A \ X) \ D) ((A \ Y) \ D)

def LinkRank : Prop :=
  ∀ {V I U W : Type} [Fintype V] [Fintype I] [Fintype U] [Fintype W]
    (f : I → Dart V) (p n : ℕ) (c : I ⊕ V → ℂ) (s : U → State V) (t : W → State V),
    (lift (Set.range f)).Pack univ p → (∀ e, c e ≠ 0) → (∀ v, c (.inr v) = 1) →
    Joins (directed f) (univ.image s) (univ.image t) n →
    n ≤ ((generic f c)⁻¹.submatrix (mate ∘ s) t).rank + p

end GroupOptimization.GeneralDeltaIP.Flow.Equality

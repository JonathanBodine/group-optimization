import GeneralDeltaChallenges.ExportRegular

/-! # One diagnostic word per private block with at most three ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

def OnSites {V : Type} (A : Finset V) (x : V → ℤ) : Prop := ∀ i, i ∉ A → x i = 0

def BlockWitness : Prop :=
  ∀ {V : Type} [Fintype V] (A : Finset V), A.card ≤ 3 →
    ∀ σ : V → ℤ, Signs σ →
    ∀ W : Set (V → ℤ), (∀ x ∈ W, OnSites A x) →
    ∀ t ∈ W, ∃ w ∈ W, ∀ η : V → ℤ, Signs η →
      t ≠ 0 → σ ⬝ᵥ w = 0 → η ⬝ᵥ t = 0 → η ⬝ᵥ w = 0 → ∀ x ∈ W, η ⬝ᵥ x = 0

end GroupOptimization.GeneralDeltaIP.Flow

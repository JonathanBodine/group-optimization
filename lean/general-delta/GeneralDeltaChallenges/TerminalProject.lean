import GeneralDeltaChallenges.TerminalCuts

/-! # Projecting a rank-three interface to a public subspace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def ProjectTraces : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S X I : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → X ⊆ S → I ⊆ S → B = boundary X I Q →
    Disjoint (lin I) B → Disjoint (lin I) Q →
      ∃ u : K →ₗ[ZMod 2] Bits M, Set.InjOn u (B : Set K) ∧ B.map u ≤ even M ∧
        Traces X B u ∧ (∀ x ∈ Q, u x = t x) ∧ lin I ≤ LinearMap.ker u

def ProjectCut : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
      ∃ u : K →ₗ[ZMod 2] Bits M, Set.InjOn u (B : Set K) ∧ B.map u ≤ even M ∧
        Traces X B u ∧ Strong X B ∧ (∀ x ∈ Q, u x = t x)

end GroupOptimization.GeneralDeltaIP.Terminal

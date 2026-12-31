import GeneralDeltaChallenges.TerminalWitness

/-! # A rank-three clique on its active coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def liveBits {M : Type} (H : Space M) : Set M := {a | ∃ x ∈ H, x a ≠ 0}

def FourActive : Prop :=
  ∀ {M : Type} [Fintype M] (H : Space M), H ≤ even M → finrank (ZMod 2) H = 3 →
    (∀ a ∈ liveBits H, ∀ b ∈ liveBits H, pair a b ∈ H) →
      (liveBits H).ncard = 4 ∧ H.map (restrictCoords (ZMod 2) (liveBits H)) = even ↥(liveBits H)

def SeePairs : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (X : Set K) (B : Submodule (ZMod 2) K) (u : K →ₗ[ZMod 2] Bits M),
    finrank (ZMod 2) B = 3 → Strong X B → ¬ lin X ≤ B →
    Set.InjOn u (B : Set K) → B.map u ≤ even M → Traces X B u →
      ∀ a ∈ liveBits (B.map u), ∀ b ∈ liveBits (B.map u), a ≠ b →
        ∃ z ∈ B, IsLine X B z ∧ u z = pair a b

end GroupOptimization.GeneralDeltaIP.Terminal

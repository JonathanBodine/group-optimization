import GeneralDeltaChallenges.TerminalFour

/-! # Restricting to the four active terminal coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

def RestrictPublic : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (X : Set K) (B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Set.InjOn t (B : Set K) → Traces X B t →
    let D := liveBits (B.map t)
    let u := (restrictCoords (ZMod 2) D).comp t
    D.ncard = 4 → (B.map t).map (restrictCoords (ZMod 2) D) = even ↥D →
      Public B u ∧ Traces X B u ∧ ∀ x ∈ B, Simple (u x) ↔ Simple (t x)

end GroupOptimization.GeneralDeltaIP.Terminal

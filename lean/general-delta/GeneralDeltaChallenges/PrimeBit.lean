import GeneralDeltaChallenges.CubeDegree
import Mathlib.Data.ZMod.Basic

/-! # Detecting a change of value in a finite primary group -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def PrimeBit : Prop :=
  ∀ (K : Type) [AddCommGroup K] [Fintype K] {p n : ℕ} [Fact p.Prime],
    (∀ x : K, (p^n) • x = 0) → ∀ d : ℕ, ∃ D : ℕ,
    ∀ {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → K}, Degree d f →
      ∃ h : Finset V → ZMod p, Degree D h ∧ h ∅ = 0 ∧ ∀ X, f X ≠ f ∅ → h X = 1

end GroupOptimization.GeneralDeltaIP.PolyHit

import GeneralDeltaChallenges.ExchangeFlux

/-! # Solving one family of step equations in independent coordinate positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

def Coordinates : Prop :=
  ∀ {W I V : Type} [Fintype I] [Fintype V]
    (Y : Submodule ℚ (W → ℚ)) (D : (W → ℚ) →ₗ[ℚ] (I → ℚ)) (Q : (W → ℚ) →ₗ[ℚ] (V → ℚ)),
    (∀ w ∈ Y, D w = 0 → Q w = 0) →
    ∃ (J : Type) (_ : Fintype J) (s : J → I) (C : J → V → ℚ),
      Injective s ∧ Fintype.card J = finrank ℚ (Y.map D) ∧
      (∀ t : J → ℚ, ∃ w ∈ Y, D w ∘ s = t) ∧
      ∀ w ∈ Y, ∀ v, Q w v = ∑ j, D w (s j) * C j v

def Solve : Prop :=
  ∀ {W I V J : Type} [Fintype J] [Fintype V]
    (Y : Submodule ℚ (W → ℚ)) (D : (W → ℚ) →ₗ[ℚ] (I → ℚ)) (Q : (W → ℚ) →ₗ[ℚ] (V → ℚ))
    (s : J → I) (C : J → V → ℚ),
    (∀ t : J → ℚ, ∃ w ∈ Y, D w ∘ s = t) →
    (∀ w ∈ Y, ∀ v, Q w v = ∑ j, D w (s j) * C j v) →
    ∀ (u : V → ℚ) (x : J → ℚ),
      (∀ w ∈ Y, (D w ∘ s) ⬝ᵥ x = Q w ⬝ᵥ u) ↔ x = fun i ↦ C i ⬝ᵥ u

end GroupOptimization.GeneralDeltaIP.PathExchange

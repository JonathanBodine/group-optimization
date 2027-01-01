import GeneralDeltaChallenges.CliqueComponents
import GeneralDeltaChallenges.RepairRows

/-! # D.8 and D.16. Exposed binary forms -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations PairRepair Function Module

def RowConnected {E : Type} (B : Set E) (r : E → Bits E) :=
  ∀ S ⊆ B, S.Nonempty →
    (∀ i ∈ S, ∀ j ∈ B, (support (r i) ∩ support (r j)).Nonempty → j ∈ S) → S = B

def ExposedVectors : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E) (r : E → Bits E),
    IdentityRows U B r → RowConnected B r → ∀ f g : U →ₗ[ZMod 2] ZMod 2,
    f ≠ 0 → g ≠ 0 → ∃ z : U, f z = 1 ∧ g z = 1 ∧
      ∀ x ∈ U, support x ⊆ support z.val → x = 0 ∨ x = z.val

/-- Specify forms on V/V₀ by pullback to V and classes by representatives. -/
def QuotientForms : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Space E), Clique.Component U Set.univ →
    U ≤ V → finrank (ZMod 2) V ≤ finrank (ZMod 2) U + 2 →
    ∀ f : V →ₗ[ZMod 2] ZMod 2, f ≠ 0 → (∀ x : V, x.val ∈ U → f x = 0) →
    let exposes := fun t ↦ Pair.Elementary (dual U) t ∧ ∀ x : V, x.val ⬝ᵥ t = f x
    (∃ t, exposes t) ∧ ∀ t, exposes t → ∀ x : V,
      f x = 0 ↔ ∃ y : V, x.val - y.val ∈ U ∧ ∀ i ∈ support t, y.val i = 0

def ExposedForms : Prop := Clique.Together ∧ QuotientForms

end GroupOptimization.GeneralDeltaIP.Astra.Disk

import GeneralDeltaChallenges.FlowEqualityStock

/-! # Appendix I. Wedges in the quotient by a skew image -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Equality Finset Matrix Module
open scoped Classical

variable {U K L J : Type} [Field K] [Field L] {W : Submodule K (U → K)}
  {x y a b : U → K} {Y : Matrix U U K} {θ : Matrix (Fin 2) (Fin 2) K}

abbrev Two (K : Type) := Matrix (Fin 2) (Fin 2) K

def fits (W : Submodule K (U → K)) (x y a b : U → K) (θ : Two K) :=
  a - (θ 0 0 • x + θ 1 0 • y) ∈ W ∧ b - (θ 0 1 • x + θ 1 1 • y) ∈ W

variable [Fintype U]

def modulo (Y M N : Matrix U U K) :=
  ∀ u v, Y *ᵥ u = 0 → Y *ᵥ v = 0 → u ⬝ᵥ (M - N) *ᵥ v = 0

def Wedges : Prop :=
  ∀ {K U : Type} [Field K] [Fintype U] (Y : Matrix U U K), Yᵀ = -Y →
    (∀ x y a b : U → K, x-a ∈ space Y → y-b ∈ space Y →
      modulo Y (wedge x y) (wedge a b)) ∧
    (∀ x y u v : U → K,
      u ⬝ᵥ wedge x y *ᵥ v = (x ⬝ᵥ u)*(y ⬝ᵥ v) - (y ⬝ᵥ u)*(x ⬝ᵥ v)) ∧
    (∀ x y, modulo Y (wedge x y) 0 ↔ ¬ Independent (space Y) x y) ∧
    (∀ x y a b, modulo Y (wedge x y) (wedge a b) → Independent (space Y) x y →
      ∃ θ : Two K, fits (space Y) x y a b θ ∧ θ.det = 1 ∧
        ∀ θ' : Two K, fits (space Y) x y a b θ' → θ' = θ) ∧
    ∀ {L : Type} [Field L] (φ : K →+* L),
      (∀ x y, Independent (space Y) x y ↔
        Independent (space (Y.map φ)) (φ ∘ x) (φ ∘ y)) ∧
      ∀ (x : U → K) (H : Set (U → K)),
        x ∈ space Y ⊔ Submodule.span K H ↔
          φ ∘ x ∈ space (Y.map φ) ⊔ Submodule.span L ((fun z ↦ φ ∘ z) '' H)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
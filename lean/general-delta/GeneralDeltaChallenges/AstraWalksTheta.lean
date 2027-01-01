import GeneralDeltaChallenges.AstraWalksVariation

/-! # Appendix I. The object matrix and its derivative -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}

def sweep [Fintype J] (M N : Matrix P (State J) K) (a b a' b' : State J → K) :=
  plane K (M *ᵥ a) (M *ᵥ b) ⊔ plane K (N *ᵥ a') (N *ᵥ b')

def Theta : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ),
    let M := transfer f p
    let N := paint f p γ ψ g
    let Y := discrepancy f p γ ψ g
    (∀ u : Node I P, objFree M Y u →
      ∃ θ : Two (FieldOf f p), basisChange M N Y u θ ∧ θ.det = 1 ∧
        (∀ θ', basisChange M N Y u θ' → θ' = θ) ∧
        ∃ C : Matrix P (Fin 2) (FieldOf f p), pairCols N u = pairCols M u * θ + Y * C) ∧
    ∀ {K : Type} [Field K] [Algebra ℂ K] (φ : FieldOf f p →ₐ[ℂ] K) (d : Derivation ℂ K K)
      (a b a' b' : Node I P → K),
      ((T f p γ 1).map φ).map d = wedge a b → ((T f p γ ψ).map φ).map d = wedge a' b' →
      (∀ u θ, basisChange M N Y u θ → ∀ j,
        let D := (pairCols (M.map φ) u * (θ.map φ).map d).col j
        D ∈ plane K ((M.map φ).col u) ((M.map φ).col (mate u)) ∧
          D ∈ space (Y.map φ) ⊔ sweep (M.map φ) (N.map φ) a b a' b') ∧
      ∀ (A : Finset (Node I P)) (θ : Node I P → Two (FieldOf f p)),
        Joint (space Y) M A → (∀ u ∈ A, basisChange M N Y u (θ u)) →
        (A.filter fun u ↦ ((θ u).map φ).map d ≠ 0).card ≤ 4

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
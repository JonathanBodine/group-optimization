import GeneralDeltaChallenges.AstraWalksLinks

/-! # Appendix I. Character-weighted identities and test spaces -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {side : P → Bool} {K : Type} [Field K] {ρ : G}

abbrev Side (side : P → Bool) (b : Bool) := {i // side i = b}

abbrev Vector (K : Type) (side : P → Bool) (b : Bool) := Side side b → K

abbrev Column (K : Type) (side : P → Bool) := Σ b, Vector K side b

def pad (x : Column K side) (i : P) := if h : side i = x.1 then x.2 ⟨i,h⟩ else 0

def okay (side : P → Bool) (F : Finset P) (g : ℕ) :=
  (F.filter fun i ↦ side i).card = (F.filter fun i ↦ !(side i)).card ∧ (F.filter fun i ↦ side i).card ≤ 2*(g-1)

variable [Fintype I] [Fintype P] [Fintype G]

def missing (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool)
    (ρ : G) :=
  ∀ A, binary f p A → okay side (opened A) (Fintype.card G) → ∑ u ∈ A, label γ u ≠ ρ

def test (M : Matrix P P K) (x y : Column K side) := pad x ⬝ᵥ M *ᵥ pad y

/-- A matrix is listed column by column, retaining the supported side. -/
def Fourier : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool) (ρ : G),
    (∀ i, γ (leaf i) = 0) → missing f p γ side ρ →
    ∀ L, full L → ∀ U : List (Column (FieldOf f p) side),
      Test Sigma.fst U → U.length ≤ 4*(Fintype.card G-1) →
      ∑ χ : AddChar G ℂ, char _ _ χ (-ρ) * pf (fun x y ↦ T f p γ χ x y) L *
        pf (test (responseAt f p γ χ)) U = 0

def Fail (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool)
    (ψ : AddChar G ℂ) (Y : ∀ b, Submodule (FieldOf f p) (Vector (FieldOf f p) side b)) :=
  ∀ U : List (Column (FieldOf f p) side), Test Sigma.fst U → U.length ≤ 4 →
    (∀ x ∈ U, x.2 ∈ Y x.1) →
      pf (test (responseAt f p γ 1)) U = pf (test (responseAt f p γ ψ)) U

def FailedTests : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool) (ρ : G),
    (∀ i, γ (leaf i) = 0) → missing f p γ side ρ →
    ∃ (ψ : AddChar G ℂ) (Y : ∀ b, Submodule (FieldOf f p) (Vector (FieldOf f p) side b)),
      ψ ≠ 1 ∧ (∀ b, Fintype.card (Side side b) <
        Module.finrank (FieldOf f p) (Y b) + 4*(Fintype.card G)^2) ∧ Fail f p γ side ψ Y

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports

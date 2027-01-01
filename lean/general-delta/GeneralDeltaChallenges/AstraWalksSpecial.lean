import GeneralDeltaChallenges.AstraWalksLinks
import GeneralDeltaChallenges.AstraWalksRational
import GeneralDeltaChallenges.FlowEqualityLoss

/-! # Appendix I. Specializing and expanding transition variables -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

def evaluates {J K : Type} [Field K] (M : Set J) (x y : Rat J K) :=
  ∃ a b : Poly J K,
    let a₀ := (MvPolynomial.constantCoeff (separate K M a) : other K M)
    let b₀ := (MvPolynomial.constantCoeff (separate K M b) : other K M)
    b₀ ≠ 0 ∧ x * liftP b = liftP a ∧ y * (b₀ : Rat J K) = (a₀ : Rat J K)

def affected (f : I → Dart V) (p : P → State V) (O : Finset (I ⊕ P)) : Set (Link f p) :=
  {a | ∃ e : Transition f p, a = .inl e ∧ (e.val.1.1 ∈ O ∨ e.val.2.1 ∈ O)}

def transitions (f : I → Dart V) (p : P → State V) : Set (Link f p) := Set.range Sum.inl

abbrev Remain (O : Finset (I ⊕ P)) := {x : Node I P // x.1 ∉ O}

def Through (f : I → Dart V) (p : P → State V) (x y : Node I P) (e : Transition f p) :=
  ∃ W, fromTo (walkGraph f p) (.inl x) (.inl y) W ∧ ∃ s,
    [.inl e.val.1,.inr s,.inl (mate e.val.2)] <:+: W ∨
    [.inl e.val.2,.inr s,.inl (mate e.val.1)] <:+: W

variable [Fintype I] [Fintype P]

def deleted (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) :=
  (T f p γ χ).submatrix (fun x : Remain O ↦ x.val) (fun x : Remain O ↦ x.val)

/-- The actual retained matrix is the principal submatrix on the surviving
nodes, over the common ambient field of rational functions. -/
def DeleteObjects : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ)
    (O : Finset (I ⊕ P)),
    let M := affected f p O
    let A := T f p γ χ
    let B := deleted f p γ χ O
    IsUnit B.det ∧
    ∃ U : Matrix (Node I P) (Node I P) (FieldOf f p),
      (∀ x y, evaluates M (A⁻¹ x y) (U x y)) ∧
      (∀ x y : Remain O, U x.val y.val = B⁻¹ x y) ∧
      (∀ x y, x.1 ∈ O → y.1 ∉ O → U x y = 0 ∧ U y x = 0) ∧
      ∀ i j, Sum.inr i ∈ O → U (leaf i) (leaf j) = 0 ∧ U (leaf j) (leaf i) = 0

def WalkExpansion : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ),
    let M := transitions f p
    let A := (T f p γ χ)⁻¹
    (∀ x y, regular M (A x y)) ∧
    ∀ (i : P) (y : Node I P),
      ((¬ ∃ W, fromTo (walkGraph f p) (.inl (source i)) (.inl y) W) → A (leaf i) y = 0) ∧
      ∀ (d : Diff (Link f p) ℂ), Partial d → ∀ R : Rational.Expansion M d,
        ∃ h : A (leaf i) y ∈ R.domain, ∀ e : Transition f p,
          ¬ NoTerm (R.series ⟨_,h⟩) ⟨.inl e,e,rfl⟩ → Through f p (source i) y e

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports

import GeneralDeltaChallenges.FlowEqualityBorder
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.Localization.FractionRing

/-! # Independent variables for physical and matching edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open GainGraphs Matrix Finset Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

def leftEnd (f : I → Dart V) : I ⊕ V → State V
  | .inl i => (f i).tail
  | .inr v => (v,true)

def rightEnd (f : I → Dart V) : I ⊕ V → State V
  | .inl i => mate (f i).head
  | .inr v => (v,false)

def charge (γ : I → G) : I ⊕ V → G
  | .inl i => γ i
  | .inr _ => 0

abbrev Pol (V I : Type) := MvPolynomial (I ⊕ V) ℂ
abbrev Fn (V I : Type) := FractionRing (Pol V I)

def char (V I : Type) (j : AddChar G ℂ) (g : G) : Fn V I :=
  algebraMap (Pol V I) (Fn V I) (MvPolynomial.C (j g))

def alt {U R : Type} [CommRing R] (x y : U) (c : R) : Matrix U U R :=
  of fun a b ↦ (if x = a ∧ y = b then c else 0) - (if x = b ∧ y = a then c else 0)

def adjacency {R : Type} [CommRing R] [Fintype V] [Fintype I]
    (f : I → Dart V) (c : I ⊕ V → R) : Matrix (State V) (State V) R :=
  ∑ e, alt (leftEnd f e) (rightEnd f e) (c e)

def poly [Fintype V] [Fintype I] (f : I → Dart V) (c : I ⊕ V → ℂ) :
    Matrix (State V) (State V) (Pol V I) :=
  adjacency f (fun e ↦ MvPolynomial.X e * MvPolynomial.C (c e))

def generic [Fintype V] [Fintype I] (f : I → Dart V) (c : I ⊕ V → ℂ) :
    Matrix (State V) (State V) (Fn V I) :=
  (poly f c).map (algebraMap (Pol V I) (Fn V I))

def twist (γ : I → G) (j : AddChar G ℂ) (e : I ⊕ V) : ℂ :=
  j (charge γ e)

def response [Fintype V] [Fintype I] (f : I → Dart V) (γ : I → G) (τ : Terminals V w)
    (j : AddChar G ℂ) : Matrix (Port w) (Port w) (Fn V I) :=
  (generic f (twist γ j))⁻¹.submatrix (hole τ) (hole τ)

def MissingComparison : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    {w h : ℕ} (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (H : AddSubgroup G),
    Fintype.card G ≤ h → (∀ g, OpenWord f γ τ h g → g ∈ H) →
    (∃ a ∈ H, ¬OpenWord f γ τ h a) →
    ∃ (i : AddChar G ℂ) (P : List (Probe w (Fn V I))),
      (∃ g ∈ H, char V I i g ≠ 1) ∧ P.length ≤ 4*h ∧
      ∀ M, Test Prod.fst M → M.length ≤ 4 →
        (∀ x ∈ M, Free (fun j ↦ block (response f γ τ j)) P x) →
        pf (block (response f γ τ 1)) M = pf (block (response f γ τ i)) M

end GroupOptimization.GeneralDeltaIP.Flow.Equality

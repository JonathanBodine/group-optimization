import GeneralDeltaChallenges.FlowEqualityWedge

/-! # Variations of the transfer columns and the obstruction matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

abbrev Var (V I : Type) := Derivation ℂ (Fn V I) (Fn V I)

def variableAt (e : I ⊕ V) : Fn V I :=
  algebraMap (Pol V I) (Fn V I) (MvPolynomial.X e)

def Basis (δ : I ⊕ V → Var V I) :=
  ∀ e j, δ e (variableAt j) = if e = j then 1 else 0

variable [Fintype V] [Fintype I]

def inv (f : I → Dart V) (c : I ⊕ V → ℂ) := (generic f c)⁻¹

def expose {K : Type} [Field K] (τ : Terminals V w) (A : Matrix (State V) (State V) K)
    (s : K) : Matrix (Port w) (State V) K :=
  of fun i j ↦ scale s i.1 * A (hole τ i) j

def plain (f : I → Dart V) (τ : Terminals V w) :=
  expose τ (inv f (fun _ ↦ 1)) 1

def colored (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) :=
  expose τ (inv f (twist γ j)) s

def defect (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) :=
  residual (response f γ τ 1) (response f γ τ j) s

def ScaleFixed : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I),
    Basis δ → s ≠ 0 → (defect f γ τ j s).rank ≤ n →
    2*n+4 < (principal (response f γ τ 1) false).rank → ∀ e, δ e s = 0

end GroupOptimization.GeneralDeltaIP.Flow.Equality

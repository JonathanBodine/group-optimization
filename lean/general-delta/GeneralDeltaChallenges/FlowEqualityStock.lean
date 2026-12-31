import GeneralDeltaChallenges.FlowEqualityLoss

/-! # Bounding jointly independent mixed pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U V : Type} [Field K] [Fintype U]

def hull (W : Submodule K (U → K)) (P : Matrix U (State V) K) (A : Finset (State V)) :=
  W ⊔ Submodule.span K {p | ∃ x ∈ A, p = P.col x ∨ p = P.col (mate x)}

def Joint (W : Submodule K (U → K)) (P : Matrix U (State V) K) (A : Finset (State V)) :=
  ∀ B ⊆ A, ∀ x ∈ A, x ∉ B → Independent (hull W P B) (P.col x) (P.col (mate x))

def stockBound (n p : ℕ) := (p+1)*(2*(20*guardCost (n+2+p) p)+1)

def MixedBound : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I),
    Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
    let P := plain f τ
    let Q := colored f γ τ j s
    let Z := defect f γ τ j s
    Z.rank ≤ n → ∀ A, Joint (space Z) P A → (∀ x ∈ A, Mixed P Q Z x) →
      A.card ≤ stockBound n p

def RemovesMixing : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I),
    Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
    let P := plain f τ
    let Q := colored f γ τ j s
    let Z := defect f γ τ j s
    Z.rank ≤ n →
    ∃ W : Submodule (Fn V I) (Port w → Fn V I), space Z ≤ W ∧
      finrank (Fn V I) W ≤ n + 2*stockBound n p ∧
      ∀ x, Independent W (P.col x) (P.col (mate x)) → ¬Mixed P Q Z x

end GroupOptimization.GeneralDeltaIP.Flow.Equality

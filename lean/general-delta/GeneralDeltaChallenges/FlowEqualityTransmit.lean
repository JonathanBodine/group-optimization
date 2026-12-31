import GeneralDeltaChallenges.FlowEqualityStock

/-! # Multiplicative data on the surviving walks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

def LiveAt (f : I → Dart V) (τ : Terminals V w) (X : Finset V) :=
  Access (directed f) (univ.image τ) (both X)

def Transmit (f : I → Dart V) (γ : I → G) (τ : Terminals V w)
    (X : Finset V) (j : AddChar G ℂ) (s : Fn V I) (m : State V → Fn V I) :=
  (∀ x, LiveAt f τ X x → LiveAt f τ X (mate x) → m x * m (mate x) = s) ∧
  (∀ i, LiveAt f τ X (f i).tail → LiveAt f τ X (mate (f i).head) →
    m (f i).tail * (char V I j (γ i) * m (mate (f i).head)) = s) ∧
  (∀ i, LiveAt f τ X (τ i) → LiveAt f τ X (mate (τ i)) → m (τ i) = scale s i.1)

def Transmission : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I),
    Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
    Separated τ → Leaves f τ → (defect f γ τ j s).rank ≤ n →
    ∃ X : Finset V, X.card ≤ guardCost (n + 2*stockBound n p + p) p ∧
      ∃ m, Transmit f γ τ X j s m

def Propagation : Prop :=
  ∀ {V I G : Type} [AddCommGroup G] {w : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (X : Finset V) (s : Fn V I) (m : State V → Fn V I),
    s ≠ 0 → Transmit f γ τ X j s m → ∀ g ∈ detected f γ τ X, char V I j g = 1

end GroupOptimization.GeneralDeltaIP.Flow.Equality

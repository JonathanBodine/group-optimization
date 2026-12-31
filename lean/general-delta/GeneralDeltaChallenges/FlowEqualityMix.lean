import GeneralDeltaChallenges.FlowEqualitySwing

/-! # Mixing on a reference pair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K V U I : Type} [Field K] [Fintype U]

structure Representation (P Q : Matrix U (State V) K) (Z : Matrix U U K)
    (x : State V) (a b : K) (c : U → K) : Prop where
  free : Independent (space Z) (P.col x) (P.col (mate x))
  eqn : Q.col x = a • P.col x + b • P.col (mate x) + Z *ᵥ c

def Mixed (P Q : Matrix U (State V) K) (Z : Matrix U U K) (x : State V) :=
  ∃ a b c, Representation P Q Z x a b c ∧ b ≠ 0

def touches (f : I → Dart V) (v : V) (i : I) :=
  (f i).tail.1 = v ∨ (f i).head.1 = v

def active [Fintype V] (f : I → Dart V) (δ : I ⊕ V → Var V I) (b : Fn V I) :=
  univ.filter fun v ↦ ∃ i, touches f v i ∧ δ (.inl i) b ≠ 0

def ActiveCut : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I),
    Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
    let Z := defect f γ τ j s
    Z.rank ≤ n →
    ∀ x a b c, Representation (plain f τ) (colored f γ τ j s) Z x a b c →
      ∃ X : Finset V, X.card ≤ guardCost (n+2+p) p ∧
        ∀ y, Access (directed f) (univ.image τ) (both X) y →
          Access (directed f) (univ.image τ) (both X) (mate y) → y.1 ∉ active f δ b

def ActiveNegative : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I),
    Basis δ → (∀ e, δ e s = 0) →
    ∀ x a b c, Representation (plain f τ) (colored f γ τ j s) (defect f γ τ j s) x a b c →
      b ≠ 0 → Negative f (active f δ b)

end GroupOptimization.GeneralDeltaIP.Flow.Equality

import GeneralDeltaChallenges.FlowEqualityMix

/-! # Effects of varying the variables incident to an isolated set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V I : Type}

def trim (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ) : I ⊕ V → ℂ
  | .inl i => if (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X then 0 else c (.inl i)
  | .inr v => c (.inr v)

def Arrives [Fintype V] (f : I → Dart V) (S : Finset (State V)) (X : Finset V) :=
  Access (inside f (univ \ X)) S ∅

def Isolated (f : I → Dart V) (S : Finset (State V)) (X Y : Finset V) :=
  ∀ y, Access (directed f) S (both X) y →
    Access (directed f) S (both X) (mate y) → y.1 ∉ Y

def Varies (f : I → Dart V) (Y : Finset V) (d : Var V I) :=
  (∀ v, d (variableAt (.inr v)) = 0) ∧
  ∀ i, d (variableAt (.inl i)) ≠ 0 → (f i).tail.1 ∈ Y ∨ (f i).head.1 ∈ Y

def LostColumns : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (d : Var V I) (X Y : Finset V),
    Isolated f (univ.image τ) X Y → Varies f Y d → d s = 0 →
    ∃ W : Submodule (Fn V I) (Port w → Fn V I), finrank (Fn V I) W ≤ 20*X.card ∧
      ∀ x a b c, Representation (plain f τ) (colored f γ τ j s) (defect f γ τ j s) x a b c →
      d b ≠ 0 → ¬ Independent (space (defect f γ τ j s) ⊔ W)
        ((plain f τ).col x) ((plain f τ).col (mate x))

end GroupOptimization.GeneralDeltaIP.Flow.Equality

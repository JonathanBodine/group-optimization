import GeneralDeltaChallenges.RobustMarks

/-! # State-disjoint linkages between robust physical marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type}

def inside (f : I → Dart V) (R : Finset V) : Digraph (State V) :=
  ⟨fun x y ↦ x.1 ∈ R ∧ y.1 ∈ R ∧ (directed f).Adj x y⟩

def Joins (D : Digraph V) (S T : Finset V) (n : ℕ) : Prop :=
  ∃ L : Linkage D n, L.starts ⊆ S ∧ L.ends ⊆ T

def Linked (f : I → Dart V) (R A : Finset V) : Prop :=
  ∀ S T : Finset (State V), Sheet S → Sheet T → sites S ⊆ A → sites T ⊆ A →
    ∀ n : ℕ, n ≤ S.card → n ≤ T.card → Joins (inside f R) S T n

def MarkedLinks : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R A : Finset V) (d : ℕ),
    Persistent f R d → Robust f R A d → Linked f R A

def LongPath : Prop :=
  ∀ p a : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ {V I : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), (lift (Set.range f)).Pack univ p →
    Limited (Values f) a → ∀ L A, Trail f R L → A ⊆ used L → A.card = d → Linked f R A →
      Robust f R A d → Persistent f R d → False

def PathReduction : Prop := LongPath → NoCenter

end GroupOptimization.GeneralDeltaIP.Flow

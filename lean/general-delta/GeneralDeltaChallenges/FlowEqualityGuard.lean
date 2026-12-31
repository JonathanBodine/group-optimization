import GeneralDeltaChallenges.FlowEqualityLink

/-! # Blocking all bad edges with both ends accessible from ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset DirectedPaths
open scoped Classical

variable {U V I : Type}

inductive Access (D : Digraph U) (S X : Finset U) : U → Prop
  | start {v} : v ∈ S → v ∉ X → Access D S X v
  | step {u v} : Access D S X u → D.Adj u v → v ∉ X → Access D S X v

def Cuts (D : Digraph U) (S T X : Finset U) := ∀ y ∈ T, ¬Access D S X y

def Essential [DecidableEq U] (D : Digraph U) (S T X : Finset U) :=
  Cuts D S T X ∧ ∀ v ∈ X, ¬Cuts D S T (X.erase v)

def NearCuts : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (D : Digraph U) (S T : Finset U) (k : ℕ),
    (∀ X, Cuts D S T X → k ≤ X.card) →
    ∃ Z : Finset U, Z.card ≤ k + k*(k+1) + (k+1) ∧
      ∀ X, Essential D S T X → X.card ≤ k+1 → ∀ x ∈ X, ¬Access D S Z x

def ends (f : I → Dart V) (A : Finset (I ⊕ V)) :=
  A.image (leftEnd f) ∪ A.image (rightEnd f)

def guardCost (d p : ℕ) := 6*d + 2*d*(2*d+1) + 7*(p+1) + 1

def Guard : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (S : Finset (State V))
    (bad : I ⊕ V → Prop) (p d : ℕ),
    (lift (Set.range f)).Pack univ p →
    (∀ A, (∀ e ∈ A, bad e) → (ends f A).card = 2*A.card →
      Joins (directed f) S (ends f A) (2*A.card) → A.card ≤ d) →
    ∃ X : Finset V, X.card ≤ guardCost d p ∧
      ∀ e, bad e → Access (directed f) S (both X) (leftEnd f e) →
        Access (directed f) S (both X) (rightEnd f e) → False

end GroupOptimization.GeneralDeltaIP.Flow.Equality

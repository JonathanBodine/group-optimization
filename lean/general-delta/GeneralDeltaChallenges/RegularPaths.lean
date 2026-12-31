import GeneralDeltaChallenges.PortMatching

/-! # Rounding a symmetric request to physically disjoint paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type}

/-- The arc chain projects injectively to physical sites. -/
def RegularPath (D : Digraph (State V)) (S : Finset (State V)) (L : List (State V)) : Prop :=
  L.IsChain D.Adj ∧ (L.map Prod.fst).Nodup ∧
    ∃ h : L ≠ [], L.head h ∈ S ∧ mate (L.getLast h) ∈ S

def Routes (D : Digraph (State V)) (S : Finset (State V)) (p : ℕ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → List (State V)), S.card ≤ 2*n+p ∧
    (∀ i, RegularPath D S (P i)) ∧ Pairwise (fun i j ↦ Disjoint (used (P i)) (used (P j)))

def TracePairs : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    ∀ (S X : Finset (State V)), Sheet S → X ⊆ available S →
      Pairs (Edge D) (available S \ X) → Routes D S X.card

def RegularLinkage : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    ∀ p, (lift (Set.range f)).Pack univ p → ∀ S, Sheet S →
      Joins D S (S.image mate) S.card → Routes D S p

end GroupOptimization.GeneralDeltaIP.Flow

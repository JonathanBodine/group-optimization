import GeneralDeltaChallenges.CriticalLift

/-! # A simple physical path carrying marks stable under small deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open BrambleWall

variable {I V : Type}

/-- A sequence visits every physical site at most once. Empty
segments are harmless, but a marked path with positive order is nonempty. -/
def Trail (f : I → Dart V) (R : Finset V) (L : List (State V)) : Prop :=
  L.IsChain (directed f).Adj ∧ (L.map Prod.fst).Nodup ∧ ∀ x ∈ L, x.1 ∈ R

def used (L : List (State V)) : Finset V := (L.map Prod.fst).toFinset

def Meets (L : List (State V)) (S : Finset (State V)) : Prop :=
  ∃ x ∈ L, x ∈ S

def touched (B : Finset (Finset (State V))) (L : List (State V)) :=
  B.filter (Meets L)

def Eludes (B : Finset (Finset (State V))) (t : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ t → ∃ S ∈ B, Disjoint (sites S) X

structure Cluster (f : I → Dart V) (R : Finset V) (B : Finset (Finset (State V))) : Prop where
  strong : ∀ S ∈ B, SimpleIsStronglyConnectedSet (directed f) S
  inside : ∀ S ∈ B, sites S ⊆ R
  stable : ∀ S ∈ B, ∀ x ∈ S, mate x ∈ S

def NegativeTrail : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V)),
    SimpleIsStronglyConnectedSet (directed f) S → (∀ x ∈ S, mate x ∈ S) →
    ∃ L, Trail f (sites S) L ∧ Negative f (used L)

def DenseTrail : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
    (B : Finset (Finset (State V))) (p t : ℕ), Cluster f R B →
    (lift (Set.range f)).Pack (both R) p → Eludes B ((p+1)*t) →
      ∃ L, Trail f R L ∧ Eludes (touched B L) t

def Robust (f : I → Dart V) (R A : Finset V) (d : ℕ) : Prop :=
  A.card = d ∧ ∀ X : Finset V, X.card < d → ∀ S, Center f (R \ X) S →
    (A \ sites S).card ≤ X.card

def Marks (f : I → Dart V) (R : Finset V) (d : ℕ) : Prop :=
  ∃ L A, Trail f R L ∧ A ⊆ used L ∧ Robust f R A d

def MarkIntervals : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
    (B : Finset (Finset (State V))) (L : List (State V)) (d : ℕ),
    (∀ T ∈ B, ∃ H ⊆ R, Center f H T) → Trail f R L →
    Eludes (touched B L) (2*d*(d+1)) → Marks f R d

def RobustMarks : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (p d : ℕ), 0 < d →
    (lift (Set.range f)).Pack univ p → Persistent f R ((p+1)*(2*d*(d+1))) →
      Marks f R d

end GroupOptimization.GeneralDeltaIP.Flow

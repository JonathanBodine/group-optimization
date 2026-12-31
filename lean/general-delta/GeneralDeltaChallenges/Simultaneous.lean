import GeneralDeltaChallenges.PhysicalTracks

/-! # One physically disjoint representative for each symmetric request -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type} {D : Digraph (State V)} {r n : ℕ}

/-- Access is one-sided. Reversing a walk and flipping signs gives
the corresponding exit at the opposite state. -/
def Entry (f : I → Dart V) (R : Finset V) (b c : ℕ) (S : Finset (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))).card ≤ c * X.card

def SafeRequest : Prop :=
  ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c : ℕ)
    (D : Digraph (State V)), D ≤ inside f R → ∀ S, Entry f R b c S →
    ∀ (n : ℕ) (L : Fin n → List (State V)), (∀ i, RegularPath D S (L i)) →
      Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j))) →
      SafePaths f R b (2*c+1) L

def Samples (D : Digraph (State V)) (S : Fin r → Finset (State V)) : Prop :=
  ∃ L : Fin r → List (State V), (∀ i, RegularPath D (S i) (L i)) ∧
    Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j)))

def Offers (f : I → Dart V) (R : Finset V) (b c r n : ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ S : Fin r → Finset (State V),
    (∀ i, Sheet (S i) ∧ Entry f R b c (S i) ∧ Joins D (S i) ((S i).image mate) n) →
      Samples D S

def Simultaneous : Prop :=
  ∀ (p z : ℕ) (B : ℕ → ℕ) (r : ℕ), ∃ n : ℕ, 0 < n ∧
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (b c : ℕ),
      (lift (Set.range f)).Pack univ p → PhysicalLight f R b (2*c+1) z B →
        Offers f R b c r n

end GroupOptimization.GeneralDeltaIP.Flow

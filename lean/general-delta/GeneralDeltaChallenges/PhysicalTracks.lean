import GeneralDeltaChallenges.TrackContacts

/-! # Restrictions with both readings of each physical path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {V I : Type} {D : Digraph (State V)} {r n : ℕ}

def PhysicalPaths (D : Digraph (State V)) (L : Fin r → List (State V)) : Prop :=
  (∀ i, L i ≠ [] ∧ (L i).IsChain D.Adj ∧ ((L i).map Prod.fst).Nodup) ∧
  Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))

def SafePaths (f : I → Dart V) (R : Finset V) (b c : ℕ) (L : Fin r → List (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ L i, x ∉ T)).card ≤ c * X.card

def crowded (P : Linkage D n) (L : Fin r → List (State V)) (z : ℕ) :=
  univ.filter (fun j ↦ z ≤ (univ.filter fun i ↦
    ¬ Disjoint (used (P.paths i).verts) (used (L j))).card)

def PhysicalLight (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (L : Fin r → List (State V)),
    PhysicalPaths D L → SafePaths f R b c L → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (crowded P L z).card ≤ B n

def BothReadings : Prop :=
  ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ),
    Light f R b (2*c) z B → PhysicalLight f R b c (2*z) B

end GroupOptimization.GeneralDeltaIP.Flow

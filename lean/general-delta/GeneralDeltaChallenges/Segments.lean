import GeneralDeltaChallenges.Simultaneous

/-! # Disjoint marked segments with a single choice of direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type} {t : ℕ}

def forward (L : Fin t → List (State V)) : Finset (State V) :=
  univ.biUnion fun i ↦ (L i).toFinset

/-- Every contact with the segments is a departure in the original
reading or an arrival in the reverse reading. -/
def exterior (D : Digraph (State V)) (W : Finset (State V)) : Digraph (State V) :=
  ⟨fun x y ↦ D.Adj x y ∧ mate x ∉ W ∧ y ∉ W⟩

structure Segments (f : I → Dart V) (R A : Finset V) (b n : ℕ)
    (L : Fin t → List (State V)) (S : Fin t → Finset (State V)) : Prop where
  paths : PhysicalPaths (inside f R) L
  safe : SafePaths f R b 3 L
  sheet : Sheet (forward L)
  onPath : ∀ i, S i ⊆ (L i).toFinset
  marks : ∀ i, sites (S i) ⊆ A
  size : ∀ i, n ≤ (S i).card

def MarkedSegments : Prop :=
  ∀ {I V : Type} (f : I → Dart V) (R A : Finset V) (b n d t : ℕ),
    0 < n → b < d → t*n ≤ d → Robust f R A d →
      ∀ M, Trail f R M → A ⊆ used M →
      ∃ (L : Fin t → List (State V)) (S : Fin t → Finset (State V)), Segments f R A b n L S

def PlainReturn : Prop :=
  ∀ {I V : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
    (p t : ℕ) (L : Fin t → List (State V)), PhysicalPaths (inside f R) L →
    (lift (Set.range f)).Pack univ p →
    ∀ S : Fin t → Finset (State V), (∀ i, S i ⊆ (L i).toFinset) →
      Samples (exterior (inside f R) (forward L)) S → t ≤ p

def TrimRequest : Prop :=
  ∀ {I V : Type} (f : I → Dart V) (R : Finset V) (b n : ℕ)
    (W H : Finset (State V)), Sheet W → H ⊆ W →
    ∀ P : Linkage (inside f R) n, P.starts ⊆ H → P.ends ⊆ H.image mate →
    Anchored f R b 4 P →
    (∀ i, ∀ x ∈ (P.paths i).verts, x ∈ W → x ∈ H) →
    (∀ i, ∀ x ∈ (P.paths i).verts, mate x ∈ W → mate x ∈ H) →
      ∃ T ⊆ H, Entry f R b 8 T ∧ Joins (exterior (inside f R) W) T (T.image mate) n

def ForcedBoard : Prop :=
  ∀ p b s, 2 ≤ s → ∃ d, b < d ∧ ∀ {V I : Type} [Fintype V] (f : I → Dart V)
    (R : Finset V), (lift (Set.range f)).Pack univ p → ∀ L A, Trail f R L → A ⊆ used L →
      Linked f R A → Robust f R A d → Board f R b 78 s

end GroupOptimization.GeneralDeltaIP.Flow

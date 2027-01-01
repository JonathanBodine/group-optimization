module

public import GeneralDeltaChallenges.Paper5Walls
public import GroupOptimization.Statements.FenceTraversals
public import GroupOptimization.Statements.OuterReturns

/-! # Appendix H and the two wall bounds in Section 13.
Parallel arcs are identified in the adjacency relation. Loops are allowed.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open DirectedPaths LinkageWall BrambleWall RootedWall FenceClosure FenceTraversals
open OrderedReturns OuterReturns

def Menger : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V), SetMenger D

def Ordering : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {D : Digraph V} {r : ℕ}
    (U : Linkage D r) (H : Digraph V), 1 ≤ r → H ≤ D → RelMinimal U H →
    ∃ (φ : V → ℤ) (X : ℤ → Finset V),
      (∀ x y, U.arcGraph.Adj x y → φ x ≤ φ y ∧ (¬ H.Adj x y → φ x < φ y)) ∧
      ∀ a, (X a).card ≤ r ∧ (∀ v ∈ X a, U.UsesVertex v) ∧
        (∀ i, ((U.paths i).verts.toFinset ∩ X a).card ≤ 1) ∧
        (∀ x y, H.Adj x y → y ∉ X a → φ x ≤ a → φ y ≤ a) ∧
        SublevelIsSuffix H φ a (X a)

def Traversals : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ k w : ℕ, 0 < k ∧ 0 < w ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V)
      (L : Linkage D k) (C : Linkage D w), OrderedTraversals L C →
      ∃ H : Linkage D k, IsContactHullFamily L C H ∧
        ∃ F : AlternatingFence D (2 * s) s,
          F.arcGraph ≤ H.arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → H.UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ H.starts ∧ F.cols.ends ⊆ H.ends

def CloseFence : Prop :=
  ∀ t s : ℕ, 1 ≤ t → max (9*((t-1)*(2*t-1)+1)) (5*t+2) ≤ s →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V),
      (∀ (F : AlternatingFence D (2 * s) s) (W : Fin s → DirWalk D),
        ExteriorReturns F W → CongestionAtMost W 9 →
        HasButterflyMinor (F.withReturns W) (CylindricalGrid t)) ∧
      (∀ (r c : ℕ) (F : AlternatingFence D r c) (i₀ j₀ : ℕ) (U : Linkage D s),
        i₀ % 2 = 0 → 2 * s + 2 ≤ i₀ → i₀ + 2 * s + (2 * s + 2) ≤ r → j₀ + s ≤ c →
        U.starts ⊆ F.cols.ends → U.ends ⊆ F.cols.starts →
        (∀ x, U.UsesVertex x → x ∉ CroppedBox F s i₀ j₀) →
        HasButterflyMinor (F.withReturns fun i ↦ (U.paths i).toDirWalk) (CylindricalGrid t))

def LinkedEnds : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V)
      (F : AlternatingFence D (6*n) (3*n)), WellLinked D (F.cols.starts ∪ F.cols.ends) →
        ∃ R : Linkage D n, FullReturn F R ∧
          HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k)

def Thirds : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V)
      (p c r : ℕ), m ≤ p → m ≤ r →
      ∀ (F : AlternatingFence D (6 * p) c) (R : Linkage D r), OuterThirdReturns F R →
        HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k)

def DoubledGrid : Prop :=
  ∀ {V : Type} [Finite V] {D : Digraph V} {q : ℕ}, 2 ≤ q →
    HasButterflyMinor D (CylindricalGrid (2*q)) → Nonempty (WallSubdivision D q)

def Dense : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ z K : ℕ, 0 < z ∧ 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V)
      (A : Finset V) (p r : ℕ) (P : Linkage D p) (Q : Linkage D r),
      1 ≤ p → WellLinked D A → AnchoredAt Q A → RelMinimal P Q.arcGraph →
      CommonContacts P Q z (K * p) → Nonempty (WallSubdivision D q)

def Dichotomy : Prop :=
  ∀ q z K : ℕ, 2 ≤ q → 1 ≤ z → 1 ≤ K → ∃ T : ℕ, 1 ≤ T ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) (ℬ : Finset (Finset V)),
      SimpleIsIntersectingBramble D ℬ → SimpleHittingNumberGe ℬ T →
        Nonempty (WallSubdivision D q) ∨ LinkageAlternative D z K

def tow : ℕ → ℕ → ℕ
  | 0, n => n
  | h+1, n => 2 ^ tow h n

def wallBound (q : ℕ) := tow 500 (max 128 q)

/-- A directed cycle is a simple path with an additional arc from its
last vertex back to its first. Each is supported on its respective ring. -/
def DirectedGrid : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (ℬ : Finset (Finset V)),
    SimpleIsIntersectingBramble D ℬ → SimpleHittingNumberGe ℬ (wallBound q) →
      ∃ (W : WallSubdivision D q) (C : Linkage D q), ∀ i,
        (C.paths i).start ≠ (C.paths i).finish ∧ D.Adj (C.paths i).finish (C.paths i).start ∧
        ∀ v ∈ (C.paths i).verts, v ∈ ringVertices W i

def RootedGrid : Prop :=
  ∀ q s : ℕ, 1 ≤ s → s < q → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (ℬ : Finset (Finset V)),
    SimpleIsIntersectingBramble D ℬ → SimpleHittingNumberGe ℬ (max 1 (s-1)*wallBound q) →
      ∃ Q : Finset V → Finset V, (∀ X, X.card < s →
        IsSCCAfter D X (Q X) ∧ ∀ A ∈ ℬ, Disjoint A X → A ⊆ Q X) ∧
        ∃ W : WallSubdivision D q, ∀ X, X.card < s → ∃ i, ringVertices W i ⊆ (Q X : Set V)

end GroupOptimization.GeneralDeltaIP.AstraWalks

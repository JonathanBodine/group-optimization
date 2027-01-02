module

public import Challenges.DeltaModularIP.Defs
public import Challenges.DeltaModularIP.Shared.DirectedWalls
public import Challenges.DeltaModularIP.Shared.DirectedPaths

/-!
# Appendix H. The directed grid theorem for intersecting brambles

A digraph is given by its directed adjacency relation. The vertices form a finite type.
Path positions and family indices start at zero. In particular, an (a,b)-fence has
`2 * a` rows and `b` columns, with row zero running to the right.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open DirectedPaths FenceClosure FenceTraversals LinkageWall BrambleWall
open OrderedReturns OuterReturns

universe u

/-- Lemma H.4(ii). The vertices of the box O starting at row i + 1 and column j + 1.
Zero-based indices put the first selected row at i and the first selected column at j.
Crop the columns to the selected rows and the rows to the two extreme columns. -/
def fenceBox {V : Type u} {Γ : Digraph V} {a b : ℕ}
    (F : AlternatingFence Γ (2 * a) b) (s i j : ℕ) : Set V :=
  let rows := {x | ∃ k : Fin (2 * a), k.val ∈ Set.Ico i (i + 2 * s) ∧
    x ∈ (F.rows.paths k).verts}
  let extremes := {x | ∃ l : Fin b, (l.val = j ∨ l.val + 1 = j + s) ∧
    x ∈ (F.cols.paths l).verts}
  {x | (∃ l : Fin b, l.val ∈ Set.Ico j (j + s) ∧ x ∈ contactHull (F.cols.paths l) rows) ∨
       (∃ k : Fin (2 * a), k.val ∈ Set.Ico i (i + 2 * s) ∧
         x ∈ contactHull (F.rows.paths k) extremes)}

/-- Lemma H.1 (Menger's theorem). If deleting fewer than m vertices always leaves an
S-to-T walk, there is an S-to-T linkage of order m. The sets may overlap. -/
theorem mengersTheorem {V : Type u} [Fintype V] [DecidableEq V] (Γ : Digraph V)
    (S T : Finset V) (m : ℕ)
    (h : ∀ X : Finset V, X.card < m → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding Γ s t X) :
    ∃ P : Linkage Γ m, P.starts ⊆ S ∧ P.ends ⊆ T := by
  sorry

/-- Lemma H.2 (Ordering a minimal linkage). The integer potential φ is nondecreasing along
each path of 𝒮 and increases strictly on every arc of 𝒮 outside Ξ. Each X a consists of vertices
of 𝒮, at most one per path. Along arcs of Ξ, values ≤ a stay ≤ a unless the arc enters X a.
The extension of φ to vertices off the union of Ξ and the paths is arbitrary. -/
theorem orderingAMinimalLinkage {V : Type u} [Fintype V] [DecidableEq V]
    (Γ Ξ : Digraph V) (hΞ : Ξ ≤ Γ) (r : ℕ) (_hr : 1 ≤ r)
    (𝒮 : Linkage Γ r) (hmin : RelMinimal 𝒮 Ξ) :
    ∃ (φ : V → ℤ) (X : ℤ → Finset V),
      (∀ x y, 𝒮.arcGraph.Adj x y → φ x ≤ φ y) ∧
      (∀ x y, 𝒮.arcGraph.Adj x y → ¬ Ξ.Adj x y → φ x < φ y) ∧
      ∀ a : ℤ, (∀ v ∈ X a, 𝒮.UsesVertex v) ∧
        (∀ i, ((𝒮.paths i).verts.toFinset ∩ X a).card ≤ 1) ∧ (X a).card ≤ r ∧
        (∀ x y, Ξ.Adj x y → y ∉ X a → φ x ≤ a → φ y ≤ a) ∧
        SublevelIsSuffix Ξ φ a (X a) := by
  sorry

/-- Lemma H.3 (Fence from ordered traversals). For s ≥ 2 there are k_s, w_s such that if each of
k_s longitudinal paths Πⱼ meets all w_s traversals Cᵢ in order of i, the Cᵢ and the contact hulls Π₀
contain an (s,s)-fence with tops and bottoms inherited separately from hull starts and ends. -/
theorem fenceFromOrderedTraversals (s : ℕ) (hs : 2 ≤ s) :
    ∃ k w : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
      («Π» : Linkage Γ k) (C : Linkage Γ w), OrderedTraversals «Π» C →
      ∃ «Π₀» : Linkage Γ k, IsContactHullFamily «Π» C «Π₀» ∧
        ∃ F : AlternatingFence Γ (2 * s) s,
          F.arcGraph ≤ «Π₀».arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → «Π₀».UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ «Π₀».starts ∧ F.cols.ends ⊆ «Π₀».ends := by
  sorry

/-- Lemma H.4 (Closing a fence). For the stated bound on s, the union with the returns
has a cylindrical grid of order t as a butterfly minor in both cases. The square fence
has s exterior returns of congestion at most nine. In the second case s disjoint returns
avoid the indicated box of the larger fence. -/
theorem closingAFence (t s : ℕ) (ht : 1 ≤ t)
    (hs : let qₜ := (t - 1) * (2 * t - 1) + 1
          max (9 * qₜ) (5 * t + 2) ≤ s)
    {V : Type u} [Fintype V] [DecidableEq V] (Γ : Digraph V) :
    (∀ (F : AlternatingFence Γ (2 * s) s) (W : Fin s → DirWalk Γ),
      CongestionAtMost W 9 → ExteriorReturns F W →
      HasButterflyMinor (F.withReturns W) (CylindricalGrid t)) ∧
    (∀ (a b : ℕ) (F : AlternatingFence Γ (2 * a) b) (i j : ℕ),
      j + s ≤ b → Even i → 2 * s + 2 ≤ i → i + 2 * s + (2 * s + 2) ≤ 2 * a →
      ∀ R : Linkage Γ s, R.starts ⊆ F.cols.ends → R.ends ⊆ F.cols.starts →
        (∀ x, R.UsesVertex x → x ∉ fenceBox F s i j) →
        HasButterflyMinor (F.withReturns fun l ↦ (R.paths l).toDirWalk)
          (CylindricalGrid t)) := by
  sorry

/-- Lemma H.5 (Fences with well-linked ends). For every k ≥ 1 there is a positive integer n
such that every (3n,3n)-fence with well-linked ends admits a linkage of order n from the
last n bottoms to the first n tops whose union with the fence has the cylindrical grid of
order k as a butterfly minor. The fence has 6n rows. -/
theorem fencesWithWellLinkedEnds (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
      (F : AlternatingFence Γ (6 * n) (3 * n)),
      WellLinked Γ (F.cols.starts ∪ F.cols.ends) →
      ∃ R : Linkage Γ n, FullReturn F R ∧
        HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  sorry

/-- Lemma H.6 (Returns between the outer thirds). For every k ≥ 1 there is a positive integer m
such that, for p ≥ m, the union of a (3p,c)-fence and any linkage of order at least m from the
last ⌊c/3⌋ bottoms to the first ⌊c/3⌋ tops has the cylindrical grid of order k as a butterfly
minor. The fence has 6p rows and the linkage may meet it anywhere. -/
theorem returnsBetweenTheOuterThirds (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (V : Type u) [Fintype V] (Γ : Digraph V)
      (p c r : ℕ), m ≤ p → 1 ≤ c → m ≤ r →
      ∀ (F : AlternatingFence Γ (6 * p) c) (R : Linkage Γ r), OuterThirdReturns F R →
        HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  sorry

/-- Lemma H.7 (From grids to walls). A butterfly minor isomorphic to the cylindrical
grid of order 2q gives a subdivision of the elementary cylindrical wall of order q. -/
theorem fromGridsToWalls {V : Type u} [Finite V] (Γ : Digraph V) (q : ℕ) (_hq : 2 ≤ q)
    (h : HasButterflyMinor Γ (CylindricalGrid (2 * q))) :
    Nonempty (WallSubdivision Γ q) := by
  sorry

/-- Lemma H.8 (Dense intersections give a wall). For q ≥ 2, the closing proof of Theorem 13.1
gives positive z and ξ with `max z ξ ≤ SignedCycles.tow 216 (max 128 q)`. Suppose Q is anchored
at a well-linked set and P has order p ≥ 1 and is minimal relative to Q. If z paths of P meet
at least ξp common paths of Q, there is a subdivision of the elementary cylindrical wall of
order q. -/
theorem denseIntersectionsGiveAWall (q : ℕ) (hq : 2 ≤ q) :
    ∃ z ξ : ℕ, 1 ≤ z ∧ 1 ≤ ξ ∧ max z ξ ≤ SignedCycles.tow 216 (max 128 q) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
        (𝒳 : Finset V) (p r : ℕ) (Q : Linkage Γ r) (P : Linkage Γ p),
        WellLinked Γ 𝒳 → AnchoredAt Q 𝒳 → 1 ≤ p → RelMinimal P Q.arcGraph →
        CommonContacts P Q z (ξ * p) → Nonempty (WallSubdivision Γ q) := by
  sorry

/-- Lemma H.9 (Bramble dichotomy). For every q ≥ 2 and positive z and ξ, there is a threshold T.
An intersecting bramble of order at least T forces a wall subdivision of order q or a well-linked
set with an anchored linkage Q and a linkage P of order p ≥ 1 minimal relative to Q such that
z paths of P meet at least ξp common paths of Q. For `Y₀ = max 128 q`, the closing proof of
Theorem 13.1 gives `T ≤ SignedCycles.tow 500 Y₀` whenever `max z ξ ≤ SignedCycles.tow 216 Y₀`. -/
theorem brambleDichotomy (q z ξ : ℕ) (hq : 2 ≤ q) (hz : 1 ≤ z) (hξ : 1 ≤ ξ) :
    ∃ T : ℕ, (max z ξ ≤ SignedCycles.tow 216 (max 128 q) →
        T ≤ SignedCycles.tow 500 (max 128 q)) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
        (ℬ : Finset (Finset V)), SimpleIsIntersectingBramble Γ ℬ → SimpleHittingNumberGe ℬ T →
        Nonempty (WallSubdivision Γ q) ∨
        ∃ (𝒳 : Finset V) (p r : ℕ) (Q : Linkage Γ r) (P : Linkage Γ p),
          WellLinked Γ 𝒳 ∧ AnchoredAt Q 𝒳 ∧ 1 ≤ p ∧ RelMinimal P Q.arcGraph ∧
          CommonContacts P Q z (ξ * p) := by
  sorry

end GroupOptimization.DeltaModularIP
